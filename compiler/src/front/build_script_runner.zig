//! Restricted build.rs evaluator. No host process, filesystem or environment access.
const std = @import("std");
const lexer = @import("lexer.zig");
const ValId = @import("../valid_store.zig").ValId;
const Str = []const u8;
const A = std.mem.Allocator;
const List = std.ArrayList(Str);
const bad = error.UnsupportedBuildScript;
const EvalError = error{ UnsupportedBuildScript, BuildScriptDepth, MissingBuildVariable, InvalidOutputPath, InvalidLiteral, OutOfMemory };
pub const out_dir = @import("macro.zig").virtual_out_dir;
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
        try e.main();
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
            if (e.eat("if")) {
                const lhs = try e.expr(0);
                const cond = if (e.eat("==")) eq(lhs, try e.expr(0)) else if (e.eat("!=")) !eq(lhs, try e.expr(0)) else if (eq(lhs, "true")) true else if (eq(lhs, "false")) false else return bad;
                try e.block(d + 1, cond);
                if (e.eat("else")) try e.block(d + 1, !cond);
                continue;
            }
            if (e.eat("let")) {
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
