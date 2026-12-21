//! CLI and MCP share immutable snapshots. Replay only declarations and bindings.
//! --fork=NAME creates a branch and directs any following code to it.
//! --hypotheses consumes the remaining arguments as independent expressions.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const A = std.mem.Allocator;
const Bytes = []const u8;
const V = std.json.Value;
const Init = std.process.Init;
const common = @import("common.zig");
const eq = common.eq;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const jit = @import("../codegen/jit.zig");
const arm = @import("../codegen/aarch64.zig");
const opt = @import("../ir/opt.zig");
const images = @import("../store/jit_image.zig");
const summary = @import("../store/fn_summary.zig");
const Blake3 = std.crypto.hash.Blake3;
const release_tier = 1;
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
    step_valid: ?Bytes = null,
    jit_cache_hit: bool = false,
    elapsed_ms: f64 = 0,

    fn failure(a: A, kind: Bytes) !Result {
        return .{ .ok = false, .diagnostics = try a.dupe(typeck.Diagnostic, &.{.{ .kind = kind }}) };
    }
};

const sandbox_init = @import("../store/os_fast.zig").sandbox_init;

// Drain stdout concurrently with execution. A successful child appends its
// scalar return register as a fixed-size trailer, outside the text protocol.
fn execute(a: A, image: images.Image, hit: bool) !Result {
    if (comptime !supported) return error.UnsupportedPlatform;
    if (image.kind != .scalar and image.kind != .void_ret) return error.InvalidReplImage;
    var fds: [2]c_int = undefined;
    if (std.c.pipe(&fds) != 0) return error.PipeFailed;
    defer _ = std.c.close(fds[0]);
    const pid = @import("../codegen/executable_memory.zig").fork();
    if (pid == 0) {
        _ = std.c.close(fds[0]);
        if (std.c.dup2(fds[1], 1) < 0) std.c._exit(1);
        _ = std.c.close(fds[1]);
        _ = std.c.close(0);
        _ = std.c.alarm(5);
        // MAP_JIT mappings and their write protection belong to the executing process.
        const loaded = jit.JitArena.loadNamed(std.heap.page_allocator, &image.compiled, null) catch std.c._exit(5);
        if (sandbox_init("(version 1)(deny default)", 0, null) != 0) std.c._exit(4);
        const word = loaded.call0(image.main) catch std.c._exit(2);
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
    return .{ .stdout = output.items[0..end], .jit_cache_hit = hit, .value = if (image.kind == .void_ret) .null else if (image.size == 1) .{ .bool = value != 0 } else .{ .integer = value } };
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

const Cache = struct {
    store: images.Store,
    key: [32]u8,
};

fn compile(a: A, io: Io, src: Bytes, mode: Mode, cache: ?Cache) !Result {
    const start = Io.Clock.Timestamp.now(io, .boot);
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
    if (mode == .verify) return obligations(a, src, &module, names, &ws);
    _ = try opt.optimizeModuleWithOptions(a, &module.module, .{ .level = .release, .jobs = 1 });
    var compiled = try arm.compileModule(a, &module.module, .native);
    defer compiled.deinit(a);
    if (mode == .inspect) {
        var insts: usize = 0;
        var blocks: usize = 0;
        for (module.module.functions.items) |f| {
            insts += f.insts.len;
            blocks += f.blocks.items.len;
        }
        const label: Bytes = if (ty == typeck.TY_VOID) "()" else tc.builtinOwner(ty) orelse return error.UnsupportedResultType;
        return structured(a, .{ .type = label, .ssa_insts = insts, .ssa_blocks = blocks, .code_words = compiled.words.items.len, .compile_us = micros(io, start) });
    }
    const image = images.Image{
        .compiled = compiled,
        .main = module.main_fn orelse return error.NoMain,
        .opt_tier = release_tier,
        .kind = if (ty == typeck.TY_VOID) .void_ret else .scalar,
        .size = switch (ty) {
            typeck.TY_VOID => 0,
            typeck.TY_BOOL => 1,
            typeck.TY_U8...typeck.TY_ISIZE => 8,
            else => return error.UnsupportedResultType,
        },
    };
    if (cache) |c| try c.store.saveImage(a, c.key, image);
    return execute(a, image, false);
}

fn structured(a: A, data: anytype) !Result {
    return .{ .value = try std.json.parseFromSliceLeaky(V, a, try json(a, data), .{}) };
}
fn micros(io: Io, start: Io.Clock.Timestamp) u64 {
    return @intCast(@divTrunc(start.durationTo(.now(io, .boot)).raw.nanoseconds, 1000));
}

fn symbols(a: A, io: Io, path: Bytes, filter: Bytes) !Result {
    if (path.len == 0) return error.MissingPath;
    var ws = try workspace.Workspace.loadFromPath(a, io, path);
    defer ws.deinit(a);
    if (ws.totalParseErrors() + ws.totalInvalidTokens() != 0) return error.ParseError;
    var res = try resolve.resolveWorkspace(a, &ws);
    defer res.deinit(a);
    const Symbol = struct { file: Bytes, line: usize, kind: Bytes, name: Bytes };
    var rows: std.ArrayList(Symbol) = .empty;
    const Lines = struct {
        ends: std.ArrayList(u32) = .empty,
        fn before(pos: u32, end: u32) bool {
            return end < pos;
        }
    };
    const lines = try a.alloc(?Lines, ws.files.len);
    @memset(lines, null);
    for (0..res.items.len) |i| {
        const item = res.items.get(i);
        const kind: Bytes = switch (item.kind) {
            .fn_def, .method_def => "fn",
            .struct_def => "struct",
            .enum_def => "enum",
            .trait_def => "trait",
            .const_def => "const",
            .module, .union_def, .type_alias, .static_def, .extern_crate, .use_import => continue,
        };
        const name = ws.interner.get(item.name);
        if (filter.len != 0 and std.mem.find(u8, name, filter) == null) continue;
        if (item.file_id >= ws.files.len) continue;
        const f = ws.files.get(item.file_id);
        if (item.ast_node >= f.ast.nodes.len) continue;
        const tok = f.ast.nodes.items(.main_tok)[item.ast_node];
        const pos = f.lexed.tokens.items(.start)[tok];
        const index = &lines[item.file_id];
        if (index.* == null) {
            index.* = .{};
            for (f.src, 0..) |c, j| if (c == '\n') {
                try index.*.?.ends.append(a, @intCast(j));
            };
        }
        try rows.append(a, .{ .file = ws.interner.get(f.path), .line = 1 + std.sort.partitionPoint(u32, index.*.?.ends.items, pos, Lines.before), .kind = kind, .name = name });
    }
    return structured(a, rows.items);
}

// A translated certificate is a proof obligation, never evidence of discharge.
fn obligations(a: A, src: Bytes, module: *lower.LoweredModule, names: []const resolve.SymId, ws: *workspace.Workspace) !Result {
    const bridge = @import("../ir/shallow_bridge.zig");
    var exported: std.ArrayList(V) = .empty;
    var unsupported: std.ArrayList(struct { name: Bytes, reason: Bytes }) = .empty;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    for (module.fn_abis.items) |abi| {
        if (abi.item_id >= names.len) continue;
        const name = ws.interner.get(names[abi.item_id]);
        if (eq(name, "main") or eq(name, "__blaze_value") or (try seen.getOrPut(a, name)).found_existing) continue;
        const model = bridge.translateTarget(a, src, name) catch |err| {
            if (err == error.OutOfMemory) return err;
            try unsupported.append(a, .{ .name = name, .reason = @errorName(err) });
            continue;
        };
        const spec = std.fmt.bytesToHex(bridge.specValId(model), .lower);
        const digest = std.fmt.bytesToHex(bridge.modelValId(model), .lower);
        const cert = try model.toCertJson(a, name, &spec, &digest);
        try exported.append(a, try std.json.parseFromSliceLeaky(V, a, cert, .{}));
    }
    return structured(a, .{ .exported = exported.items.len, .verified = 0, .obligations = exported.items, .unsupported = unsupported.items });
}
const dag = @import("repl_dag.zig");
const Mode = enum { evaluate, inspect, verify };
const Keyword = enum { @"fn", @"struct", @"enum", @"const", impl, trait, let };
const Source = struct {
    store_root: Bytes,
    session_valid: [32]u8,
    items: std.ArrayList(u8) = .empty,
    bindings: std.ArrayList(u8) = .empty,
    probes: std.ArrayList(u8) = .empty,

    fn append(self: *Source, a: A, code: Bytes, probe: bool) !bool {
        const decl = trim(if (std.mem.startsWith(u8, code, "pub ")) code[4..] else code);
        var words = std.mem.tokenizeAny(u8, decl, " \r\n\t");
        const keyword = std.meta.stringToEnum(Keyword, words.next() orelse return false) orelse return false;
        const dest = if (keyword == .let) &self.bindings else &self.items;
        try dest.appendSlice(a, code);
        if (keyword == .let and !std.mem.endsWith(u8, code, ";")) try dest.append(a, ';');
        try dest.append(a, '\n');
        if (probe and keyword == .@"fn") {
            const name = trim(std.mem.sliceTo(decl[2..], '('));
            if (std.mem.indexOfScalar(u8, name, '<') == null) try self.probes.print(a, "let _ = {s};\n", .{name});
        }
        return true;
    }
    fn load(d: dag.Dag, parent: Bytes, verify: bool) !Source {
        var s: Source = .{ .store_root = std.fs.path.dirname(d.root) orelse return error.EmptyStorePath, .session_valid = undefined };
        // History also records elapsed times and expression results. Only the
        // ordered definitions of this head affect the next compilation.
        var state = Blake3.init(.{});
        state.update("blaze.repl.v1");
        for (try d.definitions(parent)) |line| {
            if (!try s.append(d.a, line, verify)) return error.InvalidDefinition;
            state.update(&std.mem.toBytes(std.mem.nativeToLittle(u64, line.len)));
            state.update(line);
        }
        state.final(&s.session_valid);
        return s;
    }
    fn openCache(self: Source, io: Io, code: Bytes, definition: bool) !Cache {
        var expr: [32]u8 = undefined;
        var hash = Blake3.init(.{});
        hash.update(&.{@intFromBool(definition)});
        hash.update(code);
        hash.final(&expr);
        return .{
            .key = summary.compiledKey(self.session_valid, &.{expr}, release_tier, images.target_tag),
            .store = .{ .io = io, .dir = try images.openStoreDir(io, self.store_root) },
        };
    }
    fn evaluate(self: Source, a: A, io: Io, code: Bytes, mode: Mode, definition: bool) !Result {
        const statement = definition or code.len == 0 or std.mem.endsWith(u8, code, ";");
        const cache = if (mode == .evaluate) try self.openCache(io, code, definition) else null;
        defer if (cache) |c| c.store.dir.close(io);
        var result = blk: {
            if (cache) |c| {
                if (try c.store.loadImage(a, c.key, release_tier)) |image| break :blk try execute(a, image, true);
            }
            const src = try std.mem.concat(a, u8, &.{
                self.items.items,                          "\nfn __blaze_value<T>(x:T)->T{x}\nfn main() -> i64 {\n",
                self.bindings.items,                       self.probes.items,
                if (statement) "" else "__blaze_value(\n", if (definition) "" else code,
                if (statement) "\n0" else "\n)",           "\n}\n",
            });
            break :blk try compile(a, io, src, mode, cache);
        };
        if (statement and mode == .evaluate) result.value = .null;
        return result;
    }
};

const Session = struct {
    root: Bytes,
    id: Bytes = "default",
    fn open(init: Init, id: Bytes) !Session {
        const a = init.arena.allocator();
        const env = init.minimal.environ;
        const store = workspace.lookupEnv(env, "BLAZE_STORE_DIR") orelse try std.fs.path.join(a, &.{ workspace.lookupEnv(env, "HOME") orelse return error.MissingHome, ".blaze", "store" });
        if (store.len == 0) return error.EmptyStorePath;
        return .{ .root = try std.fs.path.join(a, &.{ store, "sessions" }), .id = id };
    }
    fn graph(self: Session, a: A, io: Io) dag.Dag {
        return .{ .a = a, .io = io, .root = self.root, .id = self.id };
    }
    fn batch(self: Session, a: A, io: Io, codes: []const Bytes) !Bytes {
        const d = self.graph(a, io);
        const parent = blk: {
            const lock = try d.lock();
            defer lock.close(io);
            break :blk try d.head();
        };
        const snapshot = try Source.load(d, parent, false);
        var buf: Io.Writer.Allocating = .init(a);
        try buf.writer.writeByte('[');
        for (codes, 0..) |code, i| {
            var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            defer arena.deinit();
            const temp = arena.allocator();
            const start = Io.Clock.Timestamp.now(io, .boot);
            const r = snapshot.evaluate(temp, io, trim(code), .evaluate, false) catch |err| try Result.failure(temp, @errorName(err));
            if (i != 0) try buf.writer.writeByte(',');
            try std.json.Stringify.value(.{ .code = code, .ok = r.ok, .value = r.value, .stdout = r.stdout, .elapsed_us = micros(io, start), .@"error" = if (r.diagnostics.len > 0) r.diagnostics[0].kind else if (!r.ok) @as(?Bytes, "CompilationFailed") else null }, .{}, &buf.writer);
        }
        try buf.writer.writeByte(']');
        return buf.written();
    }
    fn eval(self: Session, a: A, io: Io, code: Bytes, reset: bool) !Result {
        const start = Io.Clock.Timestamp.now(io, .boot);
        var result = self.submit(a, io, trim(code), reset, start) catch |err| try Result.failure(a, @errorName(err));
        result.session = self.id;
        result.elapsed_ms = common.elapsedMs(start, .now(io, .boot));
        return result;
    }
    fn submit(self: Session, a: A, io: Io, input: Bytes, reset: bool, start: Io.Clock.Timestamp) !Result {
        const d = self.graph(a, io);
        const observed = blk: {
            const lock = try d.lock();
            defer lock.close(io);
            if (eq(input, ":reset") or (reset and input.len == 0)) {
                try d.reset();
                return .{ .step_valid = dag.empty };
            }
            const head = try d.head();
            if (try d.command(if (reset) dag.empty else head, input)) |v| return .{ .value = v };
            break :blk head;
        };
        const parent = if (reset) dag.empty else observed;
        if (std.mem.startsWith(u8, input, ":symbols ")) {
            var args = std.mem.tokenizeAny(u8, input[9..], " \t");
            return symbols(a, io, args.next() orelse return error.MissingPath, trim(args.rest()));
        }
        const mode: Mode = if (eq(input, ":verify")) .verify else if (std.mem.startsWith(u8, input, ":inspect ")) .inspect else .evaluate;
        var src = try Source.load(d, parent, mode == .verify);
        if (eq(input, ":defs")) return .{ .value = .{ .string = try std.mem.concat(a, u8, &.{ src.items.items, src.bindings.items }) } };
        const code = switch (mode) {
            .verify => "",
            .inspect => trim(input[9..]),
            .evaluate => input,
        };
        const def = mode == .evaluate and try src.append(a, code, true);
        var result = try src.evaluate(a, io, code, mode, def);
        if (result.ok and mode == .evaluate) {
            // Compilation and guest execution never hold the store lock.
            const lock = try d.lock();
            defer lock.close(io);
            if (!eq(try d.head(), observed)) return error.SessionChanged;
            result.step_valid = try d.commit(parent, if (def) .def else .expr, code, try json(a, result.value), micros(io, start));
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
    \\{"tools":[{"name":"blaze_eval","description":"Evaluate Blaze source in a session","inputSchema":{"type":"object","oneOf":[{"required":["code"]},{"required":["hypotheses"]}],"properties":{"hypotheses":{"type":"array","items":{"type":"string"}},"code":{"type":"string"},"session":{"type":"string"},"reset":{"type":"boolean"}}}},
    \\{"name":"blaze_rpc","description":"Query Blaze. check requires params.path","inputSchema":{"type":"object","required":["method"],"properties":{"method":{"type":"string","enum":["inspect","symbols","verify","fork","undo","checkout","diff","history","check","store.status","toolchain.list","env.generations"]},"params":{"type":"object","properties":{"session":{"type":"string"},"expr":{"type":"string"},"filter":{"type":"string"},"branch":{"type":"string"},"step_valid":{"type":"string"},"valid_a":{"type":"string"},"valid_b":{"type":"string"},"n":{"type":"integer"},"path":{"type":"string"}}}}}}]}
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
    fn call(_: *Server, init: Init, params: V) !Bytes {
        const a = init.arena.allocator();
        const name = string(params, "name") orelse return error.InvalidParams;
        const args = field(params, "arguments") orelse return error.InvalidParams;
        const rpc_call = eq(name, "blaze_rpc");
        const p = if (rpc_call) field(args, "params") orelse args else args;
        if (p != .object) return error.InvalidParams;
        const id = string(p, "session") orelse if (field(p, "session") != null) return error.InvalidParams else "default";
        if (rpc_call) {
            const method = string(args, "method") orelse return error.InvalidParams;
            if (std.meta.stringToEnum(Method, method)) |m| return rpc(init, m, string(p, "path") orelse "");
            if (eq(method, "symbols")) return json(a, (try symbols(a, init.io, string(p, "path") orelse return error.MissingPath, string(p, "filter") orelse "")).value);
            const op = std.meta.stringToEnum(enum { fork, undo, checkout, history, diff, inspect, verify }, method) orelse return error.InvalidParams;
            const arg: Bytes = switch (op) {
                .fork => string(p, "branch") orelse return error.InvalidParams,
                .undo => try json(a, field(p, "n") orelse V{ .integer = 1 }),
                .checkout => string(p, "step_valid") orelse string(p, "prefix") orelse return error.InvalidParams,
                .diff => try std.mem.concat(a, u8, &.{ string(p, "valid_a") orelse return error.InvalidParams, " ", string(p, "valid_b") orelse return error.InvalidParams }),
                .inspect => string(p, "expr") orelse string(p, "code") orelse return error.InvalidParams,
                .history, .verify => "",
            };
            const session = try Session.open(init, id);
            const r = try session.eval(a, init.io, try std.mem.concat(a, u8, &.{ ":", method, " ", arg }), false);
            return if (r.ok) json(a, r.value) else json(a, r);
        }
        if (!eq(name, "blaze_eval")) return error.UnknownTool;
        const session = try Session.open(init, id);
        const reset = field(args, "reset") orelse V{ .bool = false };
        if (reset != .bool) return error.InvalidParams;
        if (field(args, "hypotheses")) |list| {
            if (list != .array or reset.bool or field(args, "code") != null) return error.InvalidParams;
            const codes = try a.alloc(Bytes, list.array.items.len);
            for (codes, list.array.items) |*c, v| c.* = if (v == .string) v.string else return error.InvalidParams;
            return session.batch(a, init.io, codes);
        }
        const code = string(args, "code") orelse return error.InvalidParams;
        return json(a, try session.eval(a, init.io, code, reset.bool));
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
    var machine = false;
    var reset = false;
    var id: Bytes = "default";
    var code: ?Bytes = null;
    var branch: ?Bytes = null;
    var batch: ?[]const Bytes = null;
    for (args, 0..) |arg, i| {
        if (eq(arg, "--json")) machine = true else if (eq(arg, "--reset")) reset = true else if (std.mem.startsWith(u8, arg, "--session=")) id = arg[10..] else if (std.mem.startsWith(u8, arg, "--fork=")) branch = arg[7..] else if (eq(arg, "--hypotheses")) {
            batch = args[i + 1 ..];
            break;
        } else if (code == null) code = arg else return error.InvalidArguments;
    }
    var session = try Session.open(init, id);
    if (batch) |codes| {
        if (!eq(cmd, "eval") or reset or code != null or branch != null or codes.len == 0) return error.InvalidArguments;
        try out.print("{s}\n", .{try session.batch(pool, io, codes)});
        return 0;
    }
    if (branch) |b| {
        if (reset or b.len == 0 or eq(cmd, "mcp")) return error.InvalidArguments;
        const fork = try std.mem.concat(pool, u8, &.{ ":fork ", b });
        if (code == null and eq(cmd, "eval")) return display(init, &session, out, fork, false, machine);
        const r = try session.eval(pool, io, fork, false);
        if (!r.ok) {
            try out.print("{s}\n", .{try json(pool, r)});
            return 1;
        }
        session.id = b;
    }
    if (eq(cmd, "eval")) return display(init, &session, out, trim(code orelse if (reset) "" else return error.MissingCode), reset, machine);
    const mcp = eq(cmd, "mcp");
    var server: Server = .{};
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
    const root = try std.fs.path.join(a, &.{ dir, "sessions" });
    var session: Session = .{ .root = root };
    const answer = try session.eval(a, io, "21 * 2", false);
    try std.testing.expectEqual(@as(i64, 42), answer.value.integer);
    try std.testing.expect((try session.eval(a, io, "true", false)).value.bool);
    const printed = try session.eval(a, io, "println!(\"hello\");", false);
    try std.testing.expect(printed.ok);
    try std.testing.expectEqualStrings("hello\n", printed.stdout);
    {
        try std.testing.expect((try session.eval(a, io, "fn sq(x: i64) -> i64 { x * x }", true)).ok);
        try std.testing.expect((try session.eval(a, io, "let b = 6;", false)).ok);
        const bad = try session.eval(a, io, "let broken = missing(;", false);
        try std.testing.expect(!bad.ok and bad.diagnostics.len > 0);
        const invalid = try session.eval(a, io, "fn bad() -> i64 { missing() }", false);
        try std.testing.expect(!invalid.ok and eq(invalid.diagnostics[0].kind, "UnknownFunction"));
        session = .{ .root = root };
        const value = try session.eval(a, io, "sq(b) + 6", false);
        try std.testing.expect(value.ok and value.value.integer == 42);
        try std.testing.expect((try session.eval(a, io, "", true)).ok);
        try std.testing.expectEqualStrings("", (try session.eval(a, io, ":defs", false)).value.string);
    }
}

test "e2e_tests. repl JIT cache reexecutes images across undo and checkout" {
    if (!supported) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    const session: Session = .{ .root = try std.fs.path.join(a, &.{ root, "sessions" }) };
    const def = try session.eval(a, io, "let n = 7;", false);
    try t.expect(def.ok);
    const cold = try session.eval(a, io, "n * 6", false);
    try t.expect(cold.ok and !cold.jit_cache_hit and cold.value.integer == 42);
    const repeat = try session.eval(a, io, "n * 6", false);
    try t.expect(repeat.jit_cache_hit and repeat.value.integer == 42);
    try t.expect((try session.eval(a, io, ":undo 2", false)).ok);
    try t.expect((try session.eval(a, io, "n * 6", false)).jit_cache_hit);
    try t.expect((try session.eval(a, io, "let n = 9;", true)).ok);
    const changed = try session.eval(a, io, "n * 6", false);
    try t.expect(changed.ok and !changed.jit_cache_hit and changed.value.integer == 54);
    const checkout = try std.mem.concat(a, u8, &.{ ":checkout ", def.step_valid.? });
    try t.expect((try session.eval(a, io, checkout, false)).ok);
    const restored = try session.eval(a, io, "n * 6", false);
    try t.expect(restored.jit_cache_hit and restored.value.integer == 42);
    const print = "println!(\"again\");";
    try t.expect((try session.eval(a, io, print, false)).ok);
    const warm = try session.eval(a, io, print, false);
    try t.expect(warm.jit_cache_hit);
    try t.expectEqualStrings("again\n", warm.stdout);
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
    var server: Server = .{};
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
        \\{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"blaze_eval","arguments":{"hypotheses":["7*9","bad("]}}}
        ,
        \\{"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"blaze_rpc","arguments":{"method":"inspect","params":{"expr":"2+3"}}}}
        ,
        \\{"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"blaze_rpc","arguments":{"method":"history"}}}
        ,
        "{",
    };
    for (requests, [_]Bytes{ "2024-11-05", "blaze_rpc", "42", "used_store", "63", "ssa_blocks", "21 * 2", "-32700" }) |req, needle| {
        const response = (try server.reply(init, req)).?;
        _ = try std.json.parseFromSliceLeaky(V, a, response, .{});
        try std.testing.expect(std.mem.indexOf(u8, response, needle) != null);
    }
}

test {
    _ = @import("env_cmd.zig");
    _ = dag;
}

test "e2e_tests. repl branch snapshot introspection and hypotheses" {
    if (!supported) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(io, ".", a);
    const session: Session = .{ .root = try std.fs.path.join(a, &.{ dir, "sessions" }) };
    const source = "fn square(x:i64)->i64{x*x}";
    const def = try session.eval(a, io, source, false);
    try std.testing.expect(def.ok);
    const graph = session.graph(a, io);
    const rows = try std.json.parseFromSliceLeaky(V, a, try session.batch(a, io, &.{ "square(4)", "unknown()", "square(5)" }), .{});
    try std.testing.expectEqual(16, field(rows.array.items[0], "value").?.integer);
    try std.testing.expect(!field(rows.array.items[1], "ok").?.bool);
    try std.testing.expectEqual(25, field(rows.array.items[2], "value").?.integer);
    const info = try session.eval(a, io, ":inspect square(3)", false);
    try std.testing.expect(info.ok);
    try std.testing.expectEqualStrings("i64", string(info.value, "type").?);
    try std.testing.expect(field(info.value, "code_words").?.integer > 0);
    const proof = try session.eval(a, io, ":verify", false);
    try std.testing.expect(proof.ok);
    try std.testing.expectEqual(1, field(proof.value, "exported").?.integer);
    try tmp.dir.writeFile(io, .{ .sub_path = "symbols.rs", .data = "\n" ++ source });
    const syms = try symbols(a, io, try std.fs.path.join(a, &.{ dir, "symbols.rs" }), "squ");
    try std.testing.expectEqual(2, field(syms.value.array.items[0], "line").?.integer);
    try std.testing.expectEqualStrings(def.step_valid.?, try graph.head());
}
