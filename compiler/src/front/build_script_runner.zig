//! Restricted build.rs evaluator. No host process, filesystem or environment access.
const std = @import("std");
const lexer = @import("lexer.zig");
const ValId = @import("../valid_store.zig").ValId;
const Str = []const u8;
const A = std.mem.Allocator;
const List = std.ArrayList(Str);
const bad = error.UnsupportedBuildScript;
const EvalError = error{ UnsupportedBuildScript, BuildScriptDepth, MissingBuildVariable, InvalidOutputPath, InvalidLiteral, OutOfMemory };
pub const out_dir = @import("macro/mod.zig").virtual_out_dir;
pub const Pair = struct { key: Str, value: Str };
fn eq(a: Str, b: Str) bool {
    return std.mem.eql(u8, a, b);
}
fn lookup(pairs: []const Pair, k: Str) ?Str {
    for (pairs) |p| if (eq(p.key, k)) return p.value;
    return null;
}
pub const Inputs = struct {
    name: Str = "",
    version: Str = "",
    target: Str = "",
    profile: Str = "debug",
    opt_level: Str = "0",
    rustc_version: Str = "rustc 1.99.0\n",
    vars: []const Pair = &.{},
    files: []const Pair = &.{},
    pub fn variable(s: Inputs, k: Str) ?Str {
        if (std.mem.startsWith(u8, k, "CARGO_PKG_VERSION_")) {
            const suffix = k["CARGO_PKG_VERSION_".len..];
            const version = s.version[0 .. std.mem.indexOfScalar(u8, s.version, '+') orelse s.version.len];
            const dash = std.mem.indexOfScalar(u8, version, '-');
            if (eq(suffix, "PRE")) return if (dash) |i| version[i + 1 ..] else "";
            var components = std.mem.splitScalar(u8, version[0 .. dash orelse version.len], '.');
            inline for (.{ "MAJOR", "MINOR", "PATCH" }) |part| {
                const component = components.next() orelse return null;
                if (eq(suffix, part)) return component;
            }
        }
        const keys = std.StaticStringMap(enum { pkg, version, target, profile, opt, out, rustc }).initComptime(.{ .{ "CARGO_PKG_NAME", .pkg }, .{ "CARGO_PKG_VERSION", .version }, .{ "TARGET", .target }, .{ "PROFILE", .profile }, .{ "OPT_LEVEL", .opt }, .{ "OUT_DIR", .out }, .{ "RUSTC", .rustc } });
        return switch (keys.get(k) orelse return lookup(s.vars, k)) {
            .pkg => s.name,
            .version => s.version,
            .target => s.target,
            .profile => s.profile,
            .opt => s.opt_level,
            .out => out_dir,
            .rustc => "rustc",
        };
    }
};
const Read = struct {
    kind: enum(u8) { variable, file, version },
    name: Str,

    fn get(r: Read, s: Inputs) ?Str {
        return switch (r.kind) {
            .variable => s.variable(r.name),
            .file => lookup(s.files, r.name),
            .version => s.rustc_version,
        };
    }
};
fn frame(h: *std.crypto.hash.Blake3, s: Str) void {
    var n: [8]u8 = undefined;
    std.mem.writeInt(u64, &n, s.len, .little);
    h.update(&n);
    h.update(s);
}
pub const BuildScriptEnv = struct {
    key: ValId,
    files: std.StringHashMapUnmanaged([]u8) = .empty,
    stdout: List = .empty,
    cfgs: List = .empty,
    rerun: List = .empty,
    rustc_env: std.StringHashMapUnmanaged(Str) = .empty,
    reads: std.ArrayList(Read) = .empty,

    fn digest(e: *const BuildScriptEnv, script: ValId, s: Inputs) ValId {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(&script);
        for (e.reads.items) |r| {
            const v = r.get(s);
            h.update(&.{ @backingInt(r.kind), @intFromBool(v != null) });
            frame(&h, r.name);
            if (v) |x| frame(&h, x);
        }
        var key: ValId = undefined;
        h.final(&key);
        return key;
    }

    fn emit(e: *BuildScriptEnv, a: A, line: Str) !void {
        try e.stdout.append(a, line);
        const body = if (std.mem.startsWith(u8, line, "cargo::")) line[7..] else if (std.mem.startsWith(u8, line, "cargo:")) line[6..] else return;
        const i = std.mem.indexOfScalar(u8, body, '=') orelse return bad;
        const k = body[0..i];
        const v = body[i + 1 ..];
        if (eq(k, "rustc-cfg")) try e.cfgs.append(a, v) else if (eq(k, "rerun-if-changed")) {
            try e.rerun.append(a, v);
            try e.reads.append(a, .{ .kind = .file, .name = v });
        } else if (eq(k, "rustc-env")) {
            const j = std.mem.indexOfScalar(u8, v, '=') orelse return bad;
            if (j == 0) return bad;
            try e.rustc_env.put(a, v[0..j], v[j + 1 ..]);
        } else return bad;
    }
};
pub const Cache = struct {
    entries: std.AutoHashMapUnmanaged(ValId, *const BuildScriptEnv) = .empty,
    pub const Result = struct { env: *const BuildScriptEnv, hit: bool };
    /// Use a session arena. Revalidate only the last observed dependencies before lexing.
    pub fn run(c: *Cache, a: A, source: Str, inputs: Inputs) !Result {
        const id = @import("../cas.zig").hashDomain("build.rs/eval/v1", source);
        if (c.entries.get(id)) |old| {
            if (eq(&old.key, &old.digest(id, inputs))) return .{ .env = old, .hit = true };
        }
        const lexed = try lexer.lex(a, source);
        if (lexed.invalid_count != 0) return bad;
        const env = try a.create(BuildScriptEnv);
        env.* = .{ .key = undefined };
        var e: Eval = .{ .a = a, .tokens = lexed.tokens, .src = source, .inputs = inputs, .env = env };
        e.main() catch |err| {
            if (err != bad) return err;
            env.* = .{ .key = undefined };
            var native: Native = .{};
            defer if (native.jit) |*j| j.deinit();
            e.i = 0;
            e.native = &native;
            try native.run(&e);
        };
        env.key = env.digest(id, inputs);
        try c.entries.put(a, id, env);
        return .{ .env = env, .hit = false };
    }
};
const Eval = struct {
    a: A,
    tokens: lexer.TokenList,
    src: Str,
    inputs: Inputs,
    env: *BuildScriptEnv,
    i: usize = 0,
    native: ?*Native = null,
    locals: std.ArrayList(Pair) = .empty,

    fn peek(e: *Eval) Str {
        const t = e.tokens.get(e.i);
        return e.src[t.start..][0..t.len];
    }

    fn pop(e: *Eval) !Str {
        const s = e.peek();
        if (s.len == 0) return bad;
        e.i += 1;
        return s;
    }

    fn eat(e: *Eval, s: Str) bool {
        if (!eq(e.peek(), s)) return false;
        e.i += 1;
        return true;
    }

    fn need(e: *Eval, s: Str) !void {
        if (!e.eat(s)) return bad;
    }

    fn local(e: *Eval, name: Str) !Str {
        var n = e.locals.items.len;
        while (n > 0) {
            n -= 1;
            const p = e.locals.items[n];
            if (eq(p.key, name)) return p.value;
        }
        return bad;
    }

    fn main(e: *Eval) !void {
        while (e.eat("use")) while (!e.eat(";")) {
            const t = try e.pop();
            if (eq(t, "as") or eq(t, "fn")) return bad;
        };
        try e.need("fn");
        try e.need("main");
        try e.need("(");
        try e.need(")");
        try e.block(0, true);
        if (e.peek().len != 0) return bad;
    }

    fn block(e: *Eval, d: usize, active: bool) EvalError!void {
        if (d > 64) return error.BuildScriptDepth;
        try e.need("{");
        const saved = e.locals.items.len;
        defer e.locals.shrinkRetainingCapacity(saved);
        while (!e.eat("}")) {
            if (!active) {
                if (eq(e.peek(), "{")) {
                    try e.block(d + 1, false);
                } else {
                    _ = try e.pop();
                }
                continue;
            }
            if (e.native) |n| {
                if (try n.statement(e, d)) continue;
            }
            if (e.eat("if")) {
                const lhs = try e.expr(0);
                const cond = if (e.eat("==")) eq(lhs, try e.expr(0)) else if (e.eat("!=")) !eq(lhs, try e.expr(0)) else if (eq(lhs, "true")) true else if (eq(lhs, "false")) false else return bad;
                try e.block(d + 1, cond);
                if (e.eat("else")) try e.block(d + 1, !cond);
                continue;
            }
            if (e.eat("let")) {
                if (e.native != null) _ = e.eat("mut");
                const name = try e.pop();
                try e.need("=");
                const value = try e.expr(0);
                try e.locals.append(e.a, .{ .key = name, .value = value });
            } else if (e.eat("println")) {
                try e.need("!");
                try e.need("(");
                const text = try e.format(0);
                var lines = std.mem.splitScalar(u8, text, '\n');
                while (lines.next()) |line| try e.env.emit(e.a, std.mem.trimEnd(u8, line, "\r"));
            } else {
                if (e.eat("std")) try e.need("::");
                try e.need("fs");
                try e.need("::");
                try e.need("write");
                try e.need("(");
                const path = try e.expr(0);
                try e.need(",");
                const data = try e.expr(0);
                _ = e.eat(",");
                try e.need(")");
                try e.unwrap();
                if (!std.mem.startsWith(u8, path, out_dir ++ "/")) return error.InvalidOutputPath;
                const rel = path[out_dir.len + 1 ..];
                var parts = std.mem.splitScalar(u8, rel, '/');
                while (parts.next()) |part| {
                    if (part.len == 0 or eq(part, "..") or eq(part, ".") or std.mem.indexOfAny(u8, part, "\\:\x00") != null) return error.InvalidOutputPath;
                }
                try e.env.files.put(e.a, try e.a.dupe(u8, rel), try e.a.dupe(u8, data));
            }
            if (!e.eat(";") and !eq(e.peek(), "}")) return bad;
        }
    }

    fn unwrap(e: *Eval) !void {
        try e.need(".");
        if (e.eat("expect")) {
            try e.need("(");
            _ = try e.literal();
        } else {
            try e.need("unwrap");
            try e.need("(");
        }
        try e.need(")");
    }

    fn literal(e: *Eval) !Str {
        const tag = e.tokens.get(e.i).tag;
        switch (tag) {
            .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit => return lexer.unescapeStringLit(e.a, try e.pop(), tag),
            else => return bad,
        }
    }

    fn format(e: *Eval, d: usize) !Str {
        const fmt = try e.literal();
        var buf: std.ArrayList(u8) = .empty;
        var i: usize = 0;
        while (i < fmt.len) : (i += 1) {
            const c = fmt[i];
            if ((c == '{' or c == '}') and i + 1 < fmt.len and fmt[i + 1] == c) {
                try buf.append(e.a, c);
                i += 1;
            } else if (c == '{') {
                const end = std.mem.indexOfScalarPos(u8, fmt, i + 1, '}') orelse return bad;
                const name = fmt[i + 1 .. end];
                const value = if (name.len != 0) try e.local(name) else blk: {
                    try e.need(",");
                    break :blk try e.expr(d + 1);
                };
                try buf.appendSlice(e.a, value);
                i = end;
            } else if (c == '}') return bad else try buf.append(e.a, c);
        }
        _ = e.eat(",");
        try e.need(")");
        return buf.items;
    }

    fn expr(e: *Eval, d: usize) EvalError!Str {
        if (d > 64) return error.BuildScriptDepth;
        _ = e.eat("&");
        if (e.native) |n| {
            const start = e.i;
            const t = try e.pop();
            const numeric = e.tokens.get(start).tag == .int_lit or eq(t, "(") or n.functions.contains(t) or operators.has(e.peek());
            e.i = start;
            if (numeric) return std.fmt.allocPrint(e.a, "{d}", .{try n.number(e)});
        }
        var value = try e.atom(d);
        while (e.eat(".")) {
            if (e.eat("stdout")) continue;
            const method = try e.pop();
            try e.need("(");
            if (eq(method, "join")) {
                const path = try e.expr(d + 1);
                if (std.mem.startsWith(u8, path, "/")) return error.InvalidOutputPath;
                value = try std.mem.concat(e.a, u8, &.{ value, "/", path });
            } else if (eq(method, "starts_with")) {
                value = if (std.mem.startsWith(u8, value, try e.expr(d + 1))) "true" else "false";
            } else if (eq(method, "trim")) {
                value = std.mem.trim(u8, value, " \t\r\n");
            } else if (!eq(method, "as_bytes") and !eq(method, "to_string")) return bad;
            try e.need(")");
        }
        return value;
    }

    fn atom(e: *Eval, d: usize) !Str {
        if (e.tokens.get(e.i).tag != .ident) return e.literal();
        if (e.eat("format")) {
            try e.need("!");
            try e.need("(");
            return e.format(d);
        }
        if (e.eat("std")) {
            try e.need("::");
            if (e.eat("path") or e.eat("process")) try e.need("::");
        }
        const name = try e.pop();
        if (!e.eat("::")) return e.local(name);
        const func = try e.pop();
        try e.need("(");
        if (e.native != null and eq(name, "String") and eq(func, "new")) {
            try e.need(")");
            return "";
        }
        const arg = try e.expr(d + 1);
        try e.need(")");
        if (eq(name, "env") and eq(func, "var")) {
            try e.env.reads.append(e.a, .{ .kind = .variable, .name = try e.a.dupe(u8, arg) });
            const v = e.inputs.variable(arg);
            if (e.eat(".")) {
                if (e.eat("is_ok")) {
                    try e.need("(");
                    try e.need(")");
                    return if (v != null) "true" else "false";
                }
                e.i -= 1;
            }
            try e.unwrap();
            return v orelse error.MissingBuildVariable;
        }
        if (e.native != null and eq(name, "String") and eq(func, "from")) return arg;
        if (eq(name, "String") and eq(func, "from_utf8")) {
            try e.unwrap();
            return arg;
        }
        if (eq(name, "String") and eq(func, "from_utf8_lossy")) return arg;
        if ((eq(name, "Path") and eq(func, "new")) or (eq(name, "PathBuf") and eq(func, "from"))) return arg;
        if (eq(name, "Command") and eq(func, "new") and eq(arg, "rustc")) {
            try e.need(".");
            try e.need("arg");
            try e.need("(");
            if (!eq(try e.expr(d + 1), "--version")) return bad;
            try e.need(")");
            try e.need(".");
            try e.need("output");
            try e.need("(");
            try e.need(")");
            try e.unwrap();
            try e.env.reads.append(e.a, .{ .kind = .version, .name = "rustc" });
            return e.inputs.rustc_version;
        }
        return bad;
    }
};

const tier = @import("../tier0/tier0_aarch64.zig");
const Slots = @import("../tier0/slot_table.zig").SlotTableJit;
const Operator = struct { op: tier.Op, precedence: u8 };
const operators = std.StaticStringMap(Operator).initComptime(.{
    .{ "<", Operator{ .op = .cmp_ult, .precedence = 1 } }, .{ "<=", Operator{ .op = .cmp_ule, .precedence = 1 } },
    .{ ">", Operator{ .op = .cmp_ugt, .precedence = 1 } }, .{ ">=", Operator{ .op = .cmp_uge, .precedence = 1 } },
    .{ "^", Operator{ .op = .bit_xor, .precedence = 2 } }, .{ "&", Operator{ .op = .bit_and, .precedence = 3 } },
    .{ "+", Operator{ .op = .add, .precedence = 4 } },     .{ "-", Operator{ .op = .sub, .precedence = 4 } },
    .{ "*", Operator{ .op = .mul, .precedence = 5 } },
});

// Only register arithmetic reaches executable memory. Control flow stays
// fuel-metered in the host, with all effects routed through Eval.
const Native = struct {
    const Function = struct { arg: Str, body: usize };
    const Kernel = struct { slot: u32, end: usize, args: [3]Str };
    functions: std.StringHashMapUnmanaged(Function) = .empty,
    kernels: std.AutoHashMapUnmanaged(usize, Kernel) = .empty,
    jit: ?Slots = null,
    fuel: usize = 100000,
    buffers: std.AutoHashMapUnmanaged(usize, std.ArrayList(u8)) = .empty,

    fn run(n: *Native, e: *Eval) !void {
        while (e.eat("use")) while (!e.eat(";")) {
            if (e.eat("as")) return bad;
            _ = try e.pop();
        };
        var main: ?usize = null;
        while (e.eat("fn")) {
            const name = try e.pop();
            try e.need("(");
            if (eq(name, "main")) {
                if (main != null) return bad;
                try e.need(")");
                main = e.i;
            } else {
                const arg = try e.pop();
                try e.need(":");
                try e.need("usize");
                try e.need(")");
                try e.need("->");
                try e.need("usize");
                if (n.functions.contains(name)) return bad;
                try n.functions.put(e.a, name, .{ .arg = arg, .body = e.i });
            }
            try e.block(0, false);
        }
        if (e.peek().len != 0) return bad;
        e.i = main orelse return bad;
        try e.block(0, true);
    }

    fn step(n: *Native) EvalError!void {
        if (n.fuel == 0) return error.BuildScriptDepth;
        n.fuel -= 1;
    }

    fn statement(n: *Native, e: *Eval, d: usize) EvalError!bool {
        if (e.eat("for")) {
            const name = try e.pop();
            try e.need("in");
            var i = try n.number(e);
            const inclusive = e.eat("..=");
            if (!inclusive) try e.need("..");
            const end = try n.number(e);
            const body = e.i;
            if (i > end or (!inclusive and i == end)) try e.block(d + 1, false);
            while (i < end or (inclusive and i == end)) {
                try n.step();
                e.i = body;
                try e.locals.append(e.a, .{ .key = name, .value = try std.fmt.allocPrint(e.a, "{d}", .{i}) });
                defer _ = e.locals.pop();
                try e.block(d + 1, true);
                if (i == end) break;
                i += 1;
            }
            return true;
        }
        if (e.eat("while")) {
            const start = e.i;
            while (true) {
                try n.step();
                e.i = start;
                const active = try n.number(e) != 0;
                try e.block(d + 1, active);
                if (!active) break;
            }
            return true;
        }
        const newline = e.eat("writeln");
        const writing = newline or e.eat("write");
        if (writing) {
            try e.need("!");
            try e.need("(");
        }
        var idx = e.locals.items.len;
        while (idx > 0) {
            idx -= 1;
            if (!e.eat(e.locals.items[idx].key)) continue;
            const old = e.locals.items[idx].value;
            if (writing or e.eat(".")) {
                const suffix = if (writing) blk: {
                    try e.need(",");
                    const text = try e.format(0);
                    try e.unwrap();
                    break :blk text;
                } else blk: {
                    try e.need("push_str");
                    try e.need("(");
                    const text = try e.expr(0);
                    try e.need(")");
                    break :blk text;
                };
                const entry = try n.buffers.getOrPut(e.a, idx);
                if (!entry.found_existing or entry.value_ptr.items.ptr != old.ptr or entry.value_ptr.items.len != old.len) {
                    entry.value_ptr.* = .empty;
                    try entry.value_ptr.appendSlice(e.a, old);
                }
                if (suffix.len > 16 * 1024 * 1024 -| old.len) return error.BuildScriptDepth;
                try entry.value_ptr.appendSlice(e.a, suffix);
                if (newline) try entry.value_ptr.append(e.a, 10);
                e.locals.items[idx].value = entry.value_ptr.items;
            } else if (e.eat("+=")) {
                const lhs = std.fmt.parseInt(u64, old, 10) catch return bad;
                const val = std.math.add(u64, lhs, try n.number(e)) catch return bad;
                e.locals.items[idx].value = try std.fmt.allocPrint(e.a, "{d}", .{val});
            } else {
                try e.need("=");
                const value = try e.expr(0);
                e.locals.items[idx].value = value;
            }
            try e.need(";");
            return true;
        }
        return false;
    }
    fn number(n: *Native, e: *Eval) EvalError!u64 {
        if (@import("builtin").cpu.arch != .aarch64 or @import("builtin").os.tag != .macos) return bad;
        const start = e.i;
        const k = n.kernels.get(start) orelse blk: {
            var b: Builder = .{ .e = e, .native = n };
            try b.parse(0, 3, 0, null);
            try b.emit(.{ .op = .ret, .lhs = 3 });
            const compiled = tier.Tier0Emitter.compileFunction(e.a, .{ .insts = b.code.items, .param_count = 3 }, .{}) catch return bad;
            if (n.jit == null) n.jit = Slots.init(e.a, 256, 65536) catch return bad;
            const kernel = Kernel{ .slot = n.kernels.count(), .end = e.i, .args = b.args };
            _ = n.jit.?.publishSlot(kernel.slot, compiled.words) catch return bad;
            try n.kernels.put(e.a, start, kernel);
            break :blk kernel;
        };
        e.i = k.end;
        var values: [3]u64 = @splat(0);
        for (k.args, 0..) |arg, j| if (arg.len != 0) {
            values[j] = std.fmt.parseInt(u64, try e.local(arg), 10) catch return bad;
        };
        return n.jit.?.call3(k.slot, values[0], values[1], values[2]) catch return bad;
    }
};

const Builder = struct {
    e: *Eval,
    native: *Native,
    args: [3]Str = @splat(""),
    code: std.ArrayList(tier.BcInst) = .empty,
    const Binding = struct { name: Str, reg: u8 };
    fn emit(b: *Builder, inst: tier.BcInst) EvalError!void {
        if (b.code.items.len >= 512) return error.BuildScriptDepth;
        try b.code.append(b.e.a, inst);
    }
    fn parse(b: *Builder, min: u8, r: u8, depth: usize, param: ?Binding) EvalError!void {
        if (r >= 15 or depth > 64) return error.BuildScriptDepth;
        const e = b.e;
        const tag = e.tokens.get(e.i).tag;
        const t = try e.pop();
        if (eq(t, "(")) {
            try b.parse(0, r, depth + 1, param);
            try e.need(")");
        } else if (tag == .int_lit) {
            const v = std.fmt.parseInt(u64, t, 0) catch return bad;
            try b.emit(.{ .op = .const_i64, .dst = r, .imm = @bitCast(v) });
        } else if (b.native.functions.get(t)) |f| {
            try e.need("(");
            try b.parse(0, r, depth + 1, param);
            try e.need(")");
            const saved = e.i;
            e.i = f.body;
            try e.need("{");
            try b.parse(0, r + 1, depth + 1, .{ .name = f.arg, .reg = r });
            try e.need("}");
            e.i = saved;
            try b.emit(.{ .op = .mov, .dst = r, .lhs = r + 1 });
        } else if (param) |p| {
            if (!eq(t, p.name)) return bad;
            try b.emit(.{ .op = .mov, .dst = r, .lhs = p.reg });
        } else {
            for (&b.args, 0..) |*arg, i| {
                if (arg.len == 0 or eq(arg.*, t)) {
                    arg.* = t;
                    try b.emit(.{ .op = .mov, .dst = r, .lhs = @intCast(i) });
                    break;
                }
            } else return bad;
        }
        while (operators.get(e.peek())) |op| {
            if (op.precedence < min) break;
            e.i += 1;
            try b.parse(op.precedence + 1, r + 1, depth + 1, param);
            try b.emit(.{ .op = op.op, .dst = r, .lhs = r, .rhs = r + 1 });
        }
    }
};
