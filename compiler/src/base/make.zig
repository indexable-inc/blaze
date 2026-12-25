//! `make`, as GNU's manual says it, one job at a time so that every run does the same things in the same order. What it
//! has no answer for (archive members, `.ONESHELL`, plugins) is refused by name.
const std = @import("std");
const tool = @import("tool.zig");
const glob = @import("glob.zig");
const sh = @import("sh.zig");
const c = std.c;
const S = tool.S;
const A = tool.A;
const eql = tool.eql;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const fmt = std.fmt;
const mem = std.mem;

const blanks = " \t";
const white = " \t\n";
const shell_name = "SHELL";
const make_flags = "MAKEFLAGS";
const bad_condition = "invalid syntax in conditional";
const object_pattern = "%.o";
const Error = tool.Error || error{Failed};
const starts = std.mem.startsWith;

const Origin = enum { default, environment, file, line, automatic };
const Value = struct { text: S, simple: bool = false, origin: Origin = .file, exported: bool = false };
const Scope = std.StringArrayHashMapUnmanaged(Value);
const Recipe = struct { lines: []const S, line: usize };
const Assign = struct { name: S, op: S, text: S };
const File = struct {
    needs: ArrayList(S) = .empty,
    first: ArrayList(S) = .empty,
    recipe: ?Recipe = null,
    stem: S = "",
    phony: bool = false,
    known: bool = false,
    assigns: ArrayList(Assign) = .empty,
    /// The rules of `::`.
    double: ArrayList(Double) = .empty,
    state: enum { new, busy, same, made } = .new,
};
const Double = struct { needs: []const S, first: []const S, recipe: ?Recipe };
const Pattern = struct { targets: []const S, needs: []const S, first: []const S, recipe: Recipe, given: bool = false };
const Found = struct { needs: []const S, first: []const S, recipe: Recipe, stem: S };

const Make = struct {
    t: *tool.Tool,
    a: A,
    vars: Scope = .empty,
    scopes: ArrayList(*Scope) = .empty,
    files: std.StringArrayHashMapUnmanaged(*File) = .empty,
    patterns: ArrayList(Pattern) = .empty,
    suffixes: ArrayList(S) = .empty,
    paths: ArrayList([2]S) = .empty,
    read_: ArrayList(S) = .empty,
    missing: ArrayList(S) = .empty,
    goal: ?S = null,
    export_all: bool = false,
    silent: bool = false,
    keep: bool = false,
    dry: bool = false,
    ignore: bool = false,
    always: bool = false,
    no_rules: bool = false,
    given: []const [2]S = &.{},
    shape: S = "",
    line: usize = 0,
    file: S = "",
    deep: usize = 0,
    ran: bool = false,

    fn fail(m: *Make, comptime how: S, args: anytype) Error {
        m.t.out.flush() catch {};
        const at = if (m.file.len == 0) "make" else try fmt.allocPrint(m.a, "{s}:{d}", .{ m.file, m.line });
        tool.put(2, try fmt.allocPrint(m.a, "{s}: *** " ++ how ++ ".  Stop.\n", .{at} ++ args)) catch {};
        return error.Failed;
    }

    // -- variables

    fn find(m: *Make, name: S) ?Value {
        var i = m.scopes.items.len;
        while (i > 0) {
            i -= 1;
            if (m.scopes.items[i].get(name)) |v| return v;
        }
        return m.vars.get(name);
    }

    fn value(m: *Make, name: S) Error!S {
        const v = m.find(name) orelse return m.automatic(name);
        if (v.simple) return v.text;
        m.deep += 1;
        defer m.deep -= 1;
        if (m.deep > 200) return m.fail("Recursive variable '{s}' references itself (eventually)", .{name});
        return m.expand(v.text);
    }

    /// `$(@D)` and `$(<F)`.
    fn automatic(m: *Make, name: S) Error!S {
        if (name.len != 2 or (name[1] != 'D' and name[1] != 'F') or mem.findScalar(u8, "@<^+?*|", name[0]) == null) {
            return "";
        }
        const v = m.find(name[0..1]) orelse return "";
        return m.each(v.text, if (name[1] == 'D') folder else base);
    }

    fn folder(a: A, w: S) Error!S {
        _ = a;
        const i = mem.findScalarLast(u8, w, '/') orelse return ".";
        return if (i == 0) "/" else w[0..i];
    }

    fn base(_: A, w: S) Error!S {
        return w[if (mem.findScalarLast(u8, w, '/')) |i| i + 1 else 0..];
    }

    fn each(m: *Make, list: S, change: *const fn (A, S) Error!S) Error!S {
        var out: ArrayList(u8) = .empty;
        var it = words(list);
        while (it.next()) |w| {
            if (out.items.len != 0) try out.append(m.a, ' ');
            try out.appendSlice(m.a, try change(m.a, w));
        }
        return out.items;
    }

    fn assign(m: *Make, to: *Scope, name: S, op: S, text: S, origin: Origin) Error!void {
        const old = to.get(name);
        // What the command line says stays, unless the file has `override`.
        if (origin == .file) if (m.vars.get(name)) |v| if (v.origin == .line) return;
        const kept = if (old) |v| v.exported else false;
        if (eql(op, "?=")) {
            if (m.find(name) != null) return;
            return to.put(m.a, name, .{ .text = text, .origin = origin });
        }
        if (eql(op, "!=")) {
            return to.put(m.a, name, .{ .text = try m.shell(try m.expand(text)), .origin = origin, .exported = kept });
        }
        if (eql(op, "+=")) {
            const v = old orelse m.find(name) orelse return to.put(m.a, name, .{ .text = text, .origin = origin });
            const more = if (v.simple) try m.expand(text) else text;
            const joined = if (v.text.len == 0) more else try fmt.allocPrint(m.a, "{s} {s}", .{ v.text, more });
            return to.put(m.a, name, .{ .text = joined, .simple = v.simple, .origin = origin, .exported = v.exported });
        }
        const simple = op.len > 1;
        try to.put(m.a, name, .{
            .text = if (simple) try m.expand(text) else text,
            .simple = simple,
            .origin = origin,
            .exported = kept,
        });
    }

    // -- expansion

    pub fn expand(m: *Make, text: S) Error!S {
        const first = mem.findScalar(u8, text, '$') orelse return text;
        var out: ArrayList(u8) = .empty;
        try out.appendSlice(m.a, text[0..first]);
        var i = first;
        while (i < text.len) {
            if (text[i] != '$' or i + 1 == text.len) {
                try out.append(m.a, text[i]);
                i += 1;
                continue;
            }
            const x = text[i + 1];
            if (x == '$') {
                try out.append(m.a, '$');
                i += 2;
            } else if (x == '(' or x == '{') {
                const end = closing(text, i + 1) orelse return m.fail("unterminated variable reference", .{});
                try out.appendSlice(m.a, try m.reference(text[i + 2 .. end]));
                i = end + 1;
            } else {
                try out.appendSlice(m.a, try m.value(text[i + 1 .. i + 2]));
                i += 2;
            }
        }
        return out.items;
    }

    /// Where the bracket at `from` closes. Only its own kind counts.
    fn closing(text: S, from: usize) ?usize {
        const open = text[from];
        const close: u8 = if (open == '(') ')' else '}';
        var deep: usize = 0;
        for (text[from..], from..) |x, i| {
            if (x == open) deep += 1;
            if (x == close) {
                deep -= 1;
                if (deep == 0) return i;
            }
        }
        return null;
    }

    const functions = [_]struct { S, usize }{
        .{ "subst", 3 },      .{ "patsubst", 3 },  .{ "strip", 1 },     .{ "findstring", 2 }, .{ "filter", 2 },
        .{ "filter-out", 2 }, .{ "sort", 1 },      .{ "word", 2 },      .{ "wordlist", 3 },   .{ "words", 1 },
        .{ "firstword", 1 },  .{ "lastword", 1 },  .{ "dir", 1 },       .{ "notdir", 1 },     .{ "suffix", 1 },
        .{ "basename", 1 },   .{ "addsuffix", 2 }, .{ "addprefix", 2 }, .{ "join", 2 },       .{ "wildcard", 1 },
        .{ "realpath", 1 },   .{ "abspath", 1 },   .{ "error", 1 },     .{ "warning", 1 },    .{ "info", 1 },
        .{ "shell", 1 },      .{ "origin", 1 },    .{ "flavor", 1 },    .{ "value", 1 },      .{ "eval", 1 },
        .{ "if", 3 },         .{ "or", 99 },       .{ "and", 99 },      .{ "foreach", 3 },    .{ "call", 99 },
    };

    fn reference(m: *Make, body: S) Error!S {
        var n: usize = 0;
        while (n < body.len and (ascii.isLower(body[n]) or body[n] == '-')) n += 1;
        if (n != 0 and n < body.len and (body[n] == ' ' or body[n] == '\t')) {
            for (functions) |f| {
                if (eql(f[0], body[0..n])) {
                    return m.function(f[0], try m.arguments(mem.trimStart(u8, body[n..], blanks), f[1]));
                }
            }
            if (eql(body[0..n], "file") or
                eql(body[0..n], "guile") or
                eql(body[0..n], "let") or
                eql(body[0..n], "intcmp"))
            {
                return m.t.unsupported("$({s})", .{body[0..n]});
            }
        }
        // `$(name:a=b)`
        if (top(body, ':')) |at| {
            if (top(body[at + 1 ..], '=')) |mid| {
                const from = try m.expand(body[at + 1 ..][0..mid]);
                const to = try m.expand(body[at + 1 ..][mid + 1 ..]);
                const all = try m.value(try m.expand(body[0..at]));
                const whole = mem.findScalar(u8, from, '%') != null;
                return m.replaced(
                    if (whole) from else try mem.concat(m.a, u8, &.{ "%", from }),
                    if (whole) to else try mem.concat(m.a, u8, &.{ "%", to }),
                    all,
                );
            }
        }
        return m.value(try m.expand(body));
    }

    fn arguments(m: *Make, text: S, most: usize) Error![]const S {
        var out: ArrayList(S) = .empty;
        var rest = text;
        while (out.items.len + 1 < most) {
            const at = top(rest, ',') orelse break;
            try out.append(m.a, rest[0..at]);
            rest = rest[at + 1 ..];
        }
        try out.append(m.a, rest);
        return out.items;
    }

    /// The first `x` outside of brackets.
    fn top(text: S, x: u8) ?usize {
        var deep: usize = 0;
        for (text, 0..) |y, i| {
            if (y == x and deep == 0) return i;
            if (y == '(' or y == '{') deep += 1;
            if ((y == ')' or y == '}') and deep != 0) deep -= 1;
        }
        return null;
    }

    fn function(make: *Make, name: S, raw: []const S) Error!S {
        const a = make.a;
        if (eql(name, "if")) {
            if (raw.len < 2) return make.fail("insufficient number of arguments to function 'if'", .{});
            const cond = mem.trim(u8, try make.expand(mem.trim(u8, raw[0], white)), white);
            return if (cond.len != 0) make.expand(raw[1]) else if (raw.len > 2) make.expand(raw[2]) else "";
        }
        if (eql(name, "or") or eql(name, "and")) {
            var last: S = "";
            for (raw) |r| {
                last = try make.expand(mem.trim(u8, r, white));
                if ((last.len != 0) == (name[0] == 'o')) return last;
            }
            return last;
        }
        if (eql(name, "foreach")) {
            if (raw.len < 3) return make.fail("insufficient number of arguments to function 'foreach'", .{});
            const variable = mem.trim(u8, try make.expand(raw[0]), blanks);
            var scope: Scope = .empty;
            var it = words(try make.expand(raw[1]));
            var out: ArrayList(u8) = .empty;
            var first = true;
            while (it.next()) |word| {
                try scope.put(a, variable, .{ .text = word, .simple = true, .origin = .automatic });
                try make.scopes.append(a, &scope);
                defer _ = make.scopes.pop();
                if (!first) try out.append(a, ' ');
                first = false;
                try out.appendSlice(a, try make.expand(raw[2]));
            }
            return out.items;
        }
        const args = try a.alloc(S, raw.len);
        for (args, raw) |*to, r| to.* = try make.expand(r);
        const least: usize = for (functions) |f| {
            if (eql(f[0], name)) break if (f[1] == 99) 1 else f[1];
        } else unreachable;
        if (args.len < least) {
            return make.fail("insufficient number of arguments ({d}) to function '{s}'", .{ args.len, name });
        }
        if (eql(name, "call")) {
            const what = mem.trim(u8, args[0], white);
            for (functions) |f| if (eql(f[0], what)) return make.function(what, raw[1..]);
            var scope: Scope = .empty;
            for (args, 0..) |arg, i| {
                try scope.put(a, try fmt.allocPrint(a, "{d}", .{i}), .{
                    .text = arg,
                    .simple = true,
                    .origin = .automatic,
                });
            }
            for (args.len..10) |i| {
                try scope.put(a, try fmt.allocPrint(a, "{d}", .{i}), .{
                    .text = "",
                    .simple = true,
                    .origin = .automatic,
                });
            }
            const definition = make.find(what) orelse return "";
            try make.scopes.append(a, &scope);
            defer _ = make.scopes.pop();
            make.deep += 1;
            defer make.deep -= 1;
            if (make.deep > 200) return make.fail("'{s}' calls itself without end", .{what});
            return if (definition.simple) definition.text else make.expand(definition.text);
        }
        const last_arg = args[args.len - 1];
        if (eql(name, "subst")) {
            return if (args[0].len == 0)
                mem.concat(a, u8, &.{ last_arg, args[1] })
            else
                mem.replaceOwned(u8, a, last_arg, args[0], args[1]);
        }
        if (eql(name, "patsubst")) {
            return make.replaced(mem.trim(u8, args[0], blanks), mem.trim(u8, args[1], blanks), last_arg);
        }
        if (eql(name, "strip")) return make.each(last_arg, same);
        if (eql(name, "findstring")) return if (mem.find(u8, last_arg, args[0]) != null) args[0] else "";
        if (eql(name, "filter") or eql(name, "filter-out")) {
            var out: ArrayList(u8) = .empty;
            var it = words(last_arg);
            while (it.next()) |word| {
                var ps = words(args[0]);
                const hit = while (ps.next()) |p| {
                    if (stem(p, word) != null) break true;
                } else false;
                if (hit != (name.len == 6)) continue;
                if (out.items.len != 0) try out.append(a, ' ');
                try out.appendSlice(a, word);
            }
            return out.items;
        }
        if (eql(name, "sort")) {
            const all = try make.split(last_arg);
            mem.sortUnstable(S, all, {}, tool.less);
            var out: ArrayList(u8) = .empty;
            for (all, 0..) |word, i| {
                if (i != 0 and eql(all[i - 1], word)) continue;
                if (i != 0) try out.append(a, ' ');
                try out.appendSlice(a, word);
            }
            return out.items;
        }
        if (eql(name, "word") or eql(name, "wordlist")) {
            const all = try make.split(last_arg);
            const from = fmt.parseInt(usize, mem.trim(u8, args[0], blanks), 10) catch
                return make.fail("non-numeric first argument to '{s}' function", .{name});
            if (from == 0) return make.fail("first argument to '{s}' function must be greater than 0", .{name});
            const to = if (args.len == 2)
                from
            else
                fmt.parseInt(usize, mem.trim(u8, args[1], blanks), 10) catch
                    return make.fail("non-numeric second argument to 'wordlist' function", .{});
            if (from > all.len or to < from) return "";
            return mem.join(a, " ", all[from - 1 .. @min(to, all.len)]);
        }
        if (eql(name, "words")) return fmt.allocPrint(a, "{d}", .{(try make.split(last_arg)).len});
        if (eql(name, "firstword") or eql(name, "lastword")) {
            const all = try make.split(last_arg);
            return if (all.len == 0) "" else if (name[0] == 'f') all[0] else all[all.len - 1];
        }
        if (eql(name, "dir")) return make.each(last_arg, struct {
            fn f(_: A, word: S) Error!S {
                return if (mem.findScalarLast(u8, word, '/')) |i| word[0 .. i + 1] else "./";
            }
        }.f);
        if (eql(name, "notdir")) return make.each(last_arg, base);
        if (eql(name, "suffix")) return make.each(try make.each(last_arg, struct {
            fn f(_: A, word: S) Error!S {
                return word[dotOf(word) orelse word.len ..];
            }
        }.f), same);
        if (eql(name, "basename")) return make.each(last_arg, struct {
            fn f(_: A, word: S) Error!S {
                return word[0 .. dotOf(word) orelse word.len];
            }
        }.f);
        if (eql(name, "addsuffix") or eql(name, "addprefix")) {
            const all = try make.split(last_arg);
            for (all) |*word| {
                word.* = try mem.concat(a, u8, if (name[3] == 's') &.{ word.*, args[0] } else &.{ args[0], word.* });
            }
            return mem.join(a, " ", all);
        }
        if (eql(name, "join")) {
            const l = try make.split(args[0]);
            const r = try make.split(last_arg);
            const out = try a.alloc(S, @max(l.len, r.len));
            for (out, 0..) |*to, i| {
                to.* = try mem.concat(a, u8, &.{ if (i < l.len) l[i] else "", if (i < r.len) r[i] else "" });
            }
            return mem.join(a, " ", out);
        }
        if (eql(name, "wildcard")) {
            var out: ArrayList(S) = .empty;
            var it = words(last_arg);
            while (it.next()) |word| try out.appendSlice(a, try glob.files(a, word));
            return mem.join(a, " ", out.items);
        }
        if (eql(name, "realpath")) {
            var out: ArrayList(S) = .empty;
            var it = words(last_arg);
            while (it.next()) |word| if (@import("files.zig").resolved(a, word)) |r| try out.append(a, r);
            return mem.join(a, " ", out.items);
        }
        if (eql(name, "abspath")) {
            const all = try make.split(last_arg);
            for (all) |*word| word.* = try std.fs.path.resolvePosix(a, &.{ try make.value("CURDIR"), word.* });
            return mem.join(a, " ", all);
        }
        if (eql(name, "error")) return make.fail("{s}", .{last_arg});
        if (eql(name, "warning")) {
            tool.put(2, try fmt.allocPrint(a, "{s}:{d}: {s}\n", .{ make.file, make.line, last_arg })) catch {};
            return "";
        }
        if (eql(name, "info")) {
            try make.t.out.print(a, "{s}\n", .{last_arg});
            return "";
        }
        if (eql(name, "shell")) return make.shell(last_arg);
        if (eql(name, "origin")) {
            const definition = make.find(last_arg) orelse return "undefined";
            return switch (definition.origin) {
                .default => "default",
                .environment => "environment",
                .file => "file",
                .line => "command line",
                .automatic => "automatic",
            };
        }
        if (eql(name, "flavor")) {
            return if (make.find(last_arg)) |definition|
                (if (definition.simple) "simple" else "recursive")
            else
                "undefined";
        }
        if (eql(name, "value")) return if (make.find(last_arg)) |definition| definition.text else "";
        const line = make.line;
        defer make.line = line;
        try make.parse(last_arg);
        return "";
    }

    fn same(_: A, w: S) Error!S {
        return w;
    }

    fn dotOf(w: S) ?usize {
        const at = mem.findScalarLast(u8, w, '.') orelse return null;
        return if (mem.findScalarPos(u8, w, at, '/') != null) null else at;
    }

    fn words(text: S) mem.TokenIterator(u8, .any) {
        return mem.tokenizeAny(u8, text, " \t\n\r");
    }

    fn split(m: *Make, text: S) Error![]S {
        var out: ArrayList(S) = .empty;
        var it = words(text);
        while (it.next()) |w| try out.append(m.a, w);
        return out.items;
    }

    /// What `%` of the pattern stands for.
    fn stem(pattern: S, w: S) ?S {
        const at = mem.findScalar(u8, pattern, '%') orelse return if (eql(pattern, w)) "" else null;
        const after = pattern[at + 1 ..];
        if (w.len < at + after.len or !starts(u8, w, pattern[0..at]) or !mem.endsWith(u8, w, after)) return null;
        return w[at .. w.len - after.len];
    }

    fn fill(a: A, pattern: S, with: S) Error!S {
        const at = mem.findScalar(u8, pattern, '%') orelse return pattern;
        return mem.concat(a, u8, &.{ pattern[0..at], with, pattern[at + 1 ..] });
    }

    fn replaced(m: *Make, from: S, to: S, all: S) Error!S {
        var out: ArrayList(u8) = .empty;
        var it = words(all);
        while (it.next()) |w| {
            if (out.items.len != 0) try out.append(m.a, ' ');
            try out.appendSlice(m.a, if (stem(from, w)) |s| try fill(m.a, to, s) else w);
        }
        return out.items;
    }

    // -- the shell

    fn environment(m: *Make) Error!*const tool.Env {
        const env = try m.a.create(tool.Env);
        env.* = try m.t.env.clone(m.a);
        const add = struct {
            fn f(mm: *Make, e: *tool.Env, scope: *const Scope) Error!void {
                for (scope.keys(), scope.values()) |k, v| {
                    const was = mm.t.env.contains(k);
                    if (!(v.exported or was or mm.export_all and v.origin == .file or v.origin == .line)) continue;
                    if (eql(k, shell_name) or eql(k, make_flags)) continue;
                    try e.put(mm.a, k, try mm.value(k));
                }
            }
        }.f;
        try add(m, env, &m.vars);
        for (m.scopes.items) |s| try add(m, env, s);
        const level = fmt.parseInt(usize, m.t.env.get("MAKELEVEL") orelse "0", 10) catch 0;
        try env.put(m.a, "MAKELEVEL", try fmt.allocPrint(m.a, "{d}", .{level + 1}));
        var flags: ArrayList(u8) = .empty;
        try flags.appendSlice(m.a, m.shape);
        if (m.given.len != 0) try flags.appendSlice(m.a, " --");
        for (m.given) |v| {
            try flags.append(m.a, ' ');
            for (try fmt.allocPrint(m.a, "{s}={s}", .{ v[0], v[1] })) |x| {
                if (x == ' ' or x == '\\') try flags.append(m.a, '\\');
                try flags.append(m.a, x);
            }
        }
        try env.put(m.a, make_flags, flags.items);
        return env;
    }

    fn start(m: *Make, line: S, wants: ?*S) Error!u8 {
        const with = mem.trim(u8, try m.value(shell_name), blanks);
        const name = std.fs.path.basenamePosix(with);
        if (!eql(name, "sh") and !eql(name, "bash") and !eql(name, "dash")) {
            return m.t.unsupported("SHELL = {s}", .{with});
        }
        const env = m.t.env;
        m.t.env = try m.environment();
        defer m.t.env = env;
        return sh.nested(m.t, line, null, wants);
    }

    fn shell(m: *Make, line: S) Error!S {
        var out: S = "";
        const code = try m.start(line, &out);
        try m.vars.put(m.a, ".SHELLSTATUS", .{ .text = try fmt.allocPrint(m.a, "{d}", .{code}), .simple = true });
        const text = try m.a.dupe(u8, mem.trimEnd(u8, out, "\n"));
        mem.replaceScalar(u8, text, '\n', ' ');
        return text;
    }

    // -- reading

    fn load(m: *Make, name: S) Error!bool {
        const text = if (eql(name, "-")) try m.t.read(name) orelse return false else blk: {
            const fd = tool.open(m.a, name, .{}) orelse return false;
            defer _ = c.close(fd);
            break :blk tool.slurp(m.a, fd) catch |err|
                return if (err == error.OutOfMemory) error.OutOfMemory else m.fail("{s}: cannot read", .{name});
        };
        // It is there only once, and a second turn reads it again.
        if (eql(name, "-")) m.t.input = text;
        const file = m.file;
        const line = m.line;
        defer {
            m.file = file;
            m.line = line;
        }
        m.file = name;
        m.line = 0;
        try m.read_.append(m.a, name);
        const list = m.vars.get("MAKEFILE_LIST") orelse Value{ .text = "" };
        try m.vars.put(m.a, "MAKEFILE_LIST", .{
            .text = try fmt.allocPrint(m.a, "{s} {s}", .{ list.text, name }),
            .simple = true,
        });
        try m.parse(text);
        return true;
    }

    fn uncommented(m: *Make, text: S) Error!S {
        const first = mem.findScalar(u8, text, '#') orelse return text;
        if (first == 0 or text[first - 1] != '\\') return text[0..first];
        var out: ArrayList(u8) = .empty;
        var i: usize = 0;
        while (i < text.len) : (i += 1) {
            if (text[i] == '#') break;
            if (text[i] == '\\' and i + 1 < text.len and text[i + 1] == '#') i += 1;
            try out.append(m.a, text[i]);
        }
        return out.items;
    }

    fn parse(m: *Make, text: S) Error!void {
        const a = m.a;
        var i: usize = 0;
        // One entry for each open conditional: whether it reads, and whether a branch of it was read.
        var conds: ArrayList(struct { on: bool, had: bool, outer: bool }) = .empty;
        var targets: ?Rule = null;
        var recipe: ArrayList(S) = .empty;
        var from: usize = 0;
        while (true) {
            if (i >= text.len) break;
            const start_ = i;
            var end = i;
            m.line += 1;
            const line = m.line;
            while (true) {
                end = mem.findScalarPos(u8, text, end, '\n') orelse text.len;
                var slashes: usize = 0;
                while (end - slashes > start_ and text[end - slashes - 1] == '\\') slashes += 1;
                if (slashes % 2 == 0 or end == text.len) break;
                end += 1;
                m.line += 1;
            }
            const raw = mem.trimEnd(u8, text[start_..end], "\r");
            i = end + 1;
            const on = conds.items.len == 0 or conds.items[conds.items.len - 1].on;
            if (raw.len != 0 and raw[0] == '\t' and targets != null) {
                if (on) {
                    if (recipe.items.len == 0) from = line;
                    try recipe.append(a, try mem.replaceOwned(u8, a, raw[1..], "\\\n\t", "\\\n"));
                }
                continue;
            }
            const joined = mem.trim(u8, try m.uncommented(try unfolded(a, raw)), blanks);
            if (joined.len == 0) continue;
            var it = words(joined);
            const first = it.next().?;
            const rest = mem.trim(u8, joined[first.len..], blanks);
            if (eql(first, "endif")) {
                if (conds.pop() == null) return m.fail("extraneous 'endif'", .{});
                continue;
            }
            const is_else = eql(first, "else");
            const cond = if (is_else) rest else joined;
            const word = mem.sliceTo(mem.sliceTo(mem.sliceTo(cond, ' '), '\t'), '(');
            const asks = eql(word, "ifeq") or eql(word, "ifneq") or eql(word, "ifdef") or eql(word, "ifndef");
            if (is_else) {
                if (conds.items.len == 0) return m.fail("extraneous 'else'", .{});
                const top_ = &conds.items[conds.items.len - 1];
                top_.on = top_.outer and !top_.had and (!asks or try m.holds(word, cond[word.len..]));
                top_.had = top_.had or top_.on;
                continue;
            }
            if (asks) {
                const yes = on and try m.holds(word, cond[word.len..]);
                try conds.append(a, .{ .on = yes, .had = yes, .outer = on });
                continue;
            }
            const defines = eql(first, "define") or (eql(first, "override") and starts(u8, rest, "define "));
            if (defines) {
                // Its lines are read whole, also where the conditional is off.
                const title = mem.trim(u8, if (eql(first, "define")) rest else rest["define".len..], blanks);
                const begin = i;
                var deep: usize = 1;
                var stop = i;
                while (i < text.len) {
                    const e = mem.findScalarPos(u8, text, i, '\n') orelse text.len;
                    const one = mem.trim(u8, text[i..e], " \t\r");
                    m.line += 1;
                    stop = i;
                    i = e + 1;
                    if (starts(u8, one, "define ")) deep += 1;
                    if (eql(one, "endef") or starts(u8, one, "endef ") or starts(u8, one, "endef#")) deep -= 1;
                    if (deep == 0) break;
                }
                if (deep != 0) return m.fail("missing 'endef', unterminated 'define'", .{});
                if (!on) continue;
                const split_ = assignment(title) orelse Assign{ .name = title, .op = "=", .text = "" };
                try m.assign(
                    &m.vars,
                    try m.expand(split_.name),
                    split_.op,
                    if (stop > begin) text[begin .. stop - 1] else "",
                    .file,
                );
                continue;
            }
            if (!on) continue;
            // Anything else ends the rule before it.
            if (targets) |r| try m.rule(r, recipe.items, from);
            targets = null;
            recipe = .empty;
            if (eql(first, "include") or eql(first, "-include") or eql(first, "sinclude")) {
                var names = words(try m.expand(rest));
                while (names.next()) |pattern| {
                    const found = try glob.files(a, pattern);
                    for (if (found.len == 0) &[_]S{pattern} else found) |name| {
                        if (try m.load(name)) continue;
                        if (first[0] == 'i') try m.missing.append(a, name) else try m.read_.append(a, name);
                    }
                }
                continue;
            }
            if (eql(first, "vpath")) {
                var parts = words(try m.expand(rest));
                const pattern = parts.next() orelse {
                    m.paths = .empty;
                    continue;
                };
                var dirs = mem.tokenizeAny(u8, parts.rest(), " \t:");
                while (dirs.next()) |d| try m.paths.append(a, .{ pattern, d });
                continue;
            }
            if (eql(first, "load") or eql(first, "-load")) return m.t.unsupported("load", .{});
            var line_ = joined;
            var origin: Origin = .file;
            var exports: ?bool = null;
            while (true) {
                var ws = words(line_);
                const w = ws.next() orelse "";
                const after = mem.trim(u8, line_[w.len..], blanks);
                if (after.len != 0 and (after[0] == '=' or starts(u8, after, ":=") or after[0] == ':')) break;
                if (eql(w, "override")) {
                    origin = .line;
                } else if (eql(w, "export")) {
                    exports = true;
                } else if (eql(w, "unexport")) {
                    exports = false;
                } else if (eql(w, "private")) {} else {
                    break;
                }
                line_ = after;
                if (after.len == 0) break;
            }
            if (eql(first, "undefine")) {
                _ = m.vars.orderedRemove(try m.expand(rest));
                continue;
            }
            if (assignment(line_)) |x| {
                const name = try m.expand(x.name);
                if (mem.findAny(u8, name, blanks) != null) return m.fail("missing separator", .{});
                try m.assign(&m.vars, name, x.op, x.text, origin);
                if (exports) |e| {
                    if (m.vars.getPtr(name)) |v| {
                        v.exported = e;
                    }
                }
                continue;
            }
            if (exports) |e| {
                if (line_.len == 0) m.export_all = e;
                var names = words(try m.expand(line_));
                while (names.next()) |n| {
                    if (m.vars.getPtr(n)) |v| {
                        v.exported = e;
                    }
                }
                continue;
            }
            targets = try m.head(joined);
            if (targets) |*r| {
                if (r.inline_) |one| {
                    try recipe.append(a, one);
                    from = line;
                }
            }
        }
        if (targets) |r| try m.rule(r, recipe.items, from);
        if (conds.items.len != 0) return m.fail("missing 'endif'", .{});
    }

    fn unfolded(a: A, raw: S) Error!S {
        if (mem.find(u8, raw, "\\\n") == null) return raw;
        var out: ArrayList(u8) = .empty;
        var rest = raw;
        while (mem.find(u8, rest, "\\\n")) |at| {
            try out.appendSlice(a, mem.trimEnd(u8, rest[0..at], blanks));
            try out.append(a, ' ');
            rest = mem.trimStart(u8, rest[at + 2 ..], blanks);
        }
        try out.appendSlice(a, rest);
        return out.items;
    }

    fn holds(m: *Make, word: S, text: S) Error!bool {
        const t = mem.trim(u8, text, blanks);
        if (eql(word, "ifdef") or eql(word, "ifndef")) {
            const v = m.find(mem.trim(u8, try m.expand(t), blanks));
            return (v != null and v.?.text.len != 0) == (word.len == 5);
        }
        var l: S = undefined;
        var r: S = undefined;
        if (t.len != 0 and t[0] == '(') {
            const end = closing(t, 0) orelse return m.fail(bad_condition, .{});
            const inner = t[1..end];
            const at = top(inner, ',') orelse return m.fail(bad_condition, .{});
            l = mem.trimEnd(u8, inner[0..at], blanks);
            r = mem.trimStart(u8, inner[at + 1 ..], blanks);
        } else {
            if (t.len == 0 or (t[0] != '"' and t[0] != '\'')) return m.fail(bad_condition, .{});
            const end = mem.findScalarPos(u8, t, 1, t[0]) orelse return m.fail(bad_condition, .{});
            l = t[1..end];
            const second = mem.trim(u8, t[end + 1 ..], blanks);
            if (second.len < 2) return m.fail(bad_condition, .{});
            r = second[1 .. mem.findScalarPos(u8, second, 1, second[0]) orelse
                return m.fail(bad_condition, .{})];
        }
        return eql(try m.expand(l), try m.expand(r)) == (word.len == 4);
    }

    /// `name op text`, when the line is an assignment and no rule.
    fn assignment(line: S) ?Assign {
        var deep: usize = 0;
        for (line, 0..) |x, i| {
            if (x == '(' or x == '{') deep += 1;
            if ((x == ')' or x == '}') and deep != 0) deep -= 1;
            if (deep != 0) continue;
            const rest = line[i..];
            const op: S = for ([_]S{ "=", ":::=", "::=", ":=", "+=", "?=", "!=" }) |o| {
                if (starts(u8, rest, o)) break o;
            } else {
                if (x == ':' or x == ';') return null;
                continue;
            };
            const name = mem.trim(u8, line[0..i], blanks);
            if (name.len == 0) return null;
            return .{ .name = name, .op = op, .text = mem.trimStart(u8, rest[op.len..], blanks) };
        }
        return null;
    }

    // -- rules

    const Rule = struct {
        targets: []const S,
        pattern: ?S = null,
        needs: S = "",
        first: S = "",
        double: bool = false,
        inline_: ?S = null,
    };

    fn head(m: *Make, line: S) Error!?Rule {
        const semi = top(line, ';');
        const text = line[0 .. semi orelse line.len];
        const at = top(text, ':') orelse {
            // An expansion may give the whole rule.
            const all = mem.trim(u8, try m.expand(text), white);
            if (all.len == 0) return null;
            if (mem.findScalar(u8, all, ':') != null and !eql(all, text)) {
                try m.parse(all);
                return null;
            }
            return m.fail("missing separator", .{});
        };
        const names = try m.split(try m.expand(text[0..at]));
        for (names) |*n| n.* = short(n.*);
        const double = at + 1 < text.len and text[at + 1] == ':';
        const rest = mem.trim(u8, text[at + 1 + @as(usize, @intFromBool(double)) ..], blanks);
        const plain = if (starts(u8, rest, "private "))
            rest[8..]
        else if (starts(u8, rest, "export "))
            rest[7..]
        else
            rest;
        if (assignment(line[at + 1 ..]) != null) {
            if (assignment(plain)) |x| {
                var y = x;
                y.text = mem.trimStart(u8, line[mem.find(u8, line, x.op).?..][x.op.len..], blanks);
                y.name = try m.expand(x.name);
                if (x.op.len > 1 and x.op[0] == ':') y.text = try m.expand(y.text);
                for (names) |n| {
                    if (mem.findScalar(u8, n, '%') != null) {
                        return m.t.unsupported("a variable of the pattern {s}", .{n});
                    }

                    try (try m.entry(n)).assigns.append(m.a, y);
                }
                return null;
            }
        }
        var out: Rule = .{ .targets = names, .double = double };
        if (semi) |s| out.inline_ = mem.trimStart(u8, line[s + 1 ..], blanks);
        var needs = try m.expand(rest);
        if (top(needs, ':')) |mid| {
            out.pattern = mem.trim(u8, needs[0..mid], blanks);
            needs = needs[mid + 1 ..];
        }
        if (mem.findScalar(u8, needs, '|')) |bar| {
            out.first = needs[bar + 1 ..];
            needs = needs[0..bar];
        }
        out.needs = needs;
        return out;
    }

    fn short(name: S) S {
        var n = name;
        while (starts(u8, n, "./") and n.len > 2) n = mem.trimStart(u8, n[2..], "/");
        return n;
    }

    fn entry(m: *Make, name: S) Error!*File {
        const slot = try m.files.getOrPut(m.a, name);
        if (!slot.found_existing) {
            slot.value_ptr.* = try m.a.create(File);
            slot.value_ptr.*.* = .{};
        }
        return slot.value_ptr.*;
    }

    fn names_(m: *Make, text: S) Error![]const S {
        var out: ArrayList(S) = .empty;
        var it = words(text);
        while (it.next()) |w| {
            if (mem.findAny(u8, w, "*?[") != null) {
                const found = try glob.files(m.a, w);
                if (found.len != 0) {
                    try out.appendSlice(m.a, found);
                    continue;
                }
            }
            if (mem.endsWith(u8, w, ")") and mem.findScalar(u8, w, '(') != null) {
                return m.t.unsupported("the archive member {s}", .{w});
            }
            try out.append(m.a, short(w));
        }
        return out.items;
    }

    fn rule(m: *Make, r: Rule, lines: []const S, line: usize) Error!void {
        const a = m.a;
        const recipe: ?Recipe = if (lines.len != 0) .{ .lines = lines, .line = line } else null;
        const needs = try m.names_(r.needs);
        const first = try m.names_(r.first);
        if (r.targets.len == 1 and r.targets[0].len > 1 and r.targets[0][0] == '.' and ascii.isUpper(r.targets[0][1])) {
            const name = r.targets[0];
            if (eql(name, ".PHONY")) {
                for (needs) |n| (try m.entry(n)).phony = true;
            } else if (eql(name, ".SUFFIXES")) {
                if (needs.len == 0) {
                    m.suffixes = .empty;
                    // The rules that make has of its own are those of the suffixes.
                    var kept: ArrayList(Pattern) = .empty;
                    for (m.patterns.items) |p| if (!p.given) try kept.append(a, p);
                    m.patterns = kept;
                } else try m.suffixes.appendSlice(a, needs);
            } else if (eql(name, ".SILENT")) {
                m.silent = m.silent or needs.len == 0;
            } else if (eql(name, ".IGNORE")) {
                m.ignore = m.ignore or needs.len == 0;
            } else if (eql(name, ".EXPORT_ALL_VARIABLES")) {
                m.export_all = true;
            } else if (eql(name, ".ONESHELL") or eql(name, ".SECONDEXPANSION") or eql(name, ".DEFAULT")) {
                return m.t.unsupported("{s}", .{name});
            }
            return;
        }
        if (r.pattern) |p| {
            for (r.targets) |target| {
                const s = stem(p, target) orelse {
                    tool.put(
                        2,
                        try fmt.allocPrint(a, "{s}:{d}: target '{s}' doesn't match the target pattern\n", .{
                            m.file,
                            m.line,
                            target,
                        }),
                    ) catch {};
                    continue;
                };
                const f = try m.entry(target);
                for (needs) |n| try f.needs.append(a, try fill(a, n, s));
                for (first) |n| try f.first.append(a, try fill(a, n, s));
                f.known = true;
                f.stem = s;
                if (recipe) |x| f.recipe = x;
                if (m.goal == null) m.goal = target;
            }
            return;
        }
        const patterned = for (r.targets) |t| {
            if (mem.findScalar(u8, t, '%') != null) break true;
        } else false;
        if (patterned) {
            const mine: Pattern = .{
                .targets = r.targets,
                .needs = needs,
                .first = first,
                .recipe = recipe orelse .{ .lines = &.{}, .line = line },
            };
            for (m.patterns.items, 0..) |p, i| {
                if (sameNames(p.targets, mine.targets) and sameNames(p.needs, mine.needs)) {
                    if (recipe == null) _ = m.patterns.orderedRemove(i) else m.patterns.items[i] = mine;
                    return;
                }
            }
            if (recipe == null) return;
            // Those of the file come before make's own.
            const at = for (m.patterns.items, 0..) |p, i| {
                if (p.given) break i;
            } else m.patterns.items.len;
            return m.patterns.insert(a, at, mine);
        }
        if (recipe != null and needs.len == 0 and r.targets.len == 1) {
            if (try m.suffixRule(r.targets[0])) |p| {
                var mine = p;
                mine.recipe = recipe.?;
                return m.patterns.insert(a, 0, mine);
            }
        }
        for (r.targets) |target| {
            const f = try m.entry(target);
            f.known = true;
            if (r.double) {
                try f.double.append(a, .{ .needs = needs, .first = first, .recipe = recipe });
            } else {
                // The prerequisites of the rule with the recipe come first: `$<` is one of them.
                if (recipe != null) try f.needs.insertSlice(a, 0, needs) else try f.needs.appendSlice(a, needs);
                try f.first.appendSlice(a, first);
                if (recipe) |x| {
                    if (f.recipe != null) {
                        tool.put(
                            2,
                            try fmt.allocPrint(a, "{s}:{d}: warning: overriding recipe for target '{s}'\n", .{
                                m.file,
                                x.line,
                                target,
                            }),
                        ) catch {};
                    }
                    f.recipe = x;
                }
            }
            if (m.goal == null and (target[0] != '.' or mem.findScalar(u8, target, '/') != null)) m.goal = target;
        }
    }

    fn sameNames(l: []const S, r: []const S) bool {
        if (l.len != r.len) return false;
        for (l, r) |x, y| if (!eql(x, y)) return false;
        return true;
    }

    fn suffixRule(m: *Make, name: S) Error!?Pattern {
        if (name.len < 2 or name[0] != '.') return null;
        for (m.suffixes.items) |s| {
            if (!starts(u8, name, s)) continue;
            const to = name[s.len..];
            const good = to.len == 0 or for (m.suffixes.items) |o| {
                if (eql(o, to)) break true;
            } else false;
            if (!good) continue;
            return .{
                .targets = try m.a.dupe(S, &.{try mem.concat(m.a, u8, &.{ "%", to })}),
                .needs = try m.a.dupe(S, &.{try mem.concat(m.a, u8, &.{ "%", s })}),
                .first = &.{},
                .recipe = undefined,
            };
        }
        return null;
    }

    // -- making

    fn time(m: *Make, name: S) ?i128 {
        return (tool.stat(m.a, name) orelse return null).mtime;
    }

    /// Where a file is that a search path may hold.
    fn place(m: *Make, name: S) Error!S {
        if (tool.stat(m.a, name) != null or name[0] == '/') return name;
        for (m.paths.items) |p| {
            if (stem(p[0], name) != null) {
                const at = short(try tool.join(m.a, p[1], name));
                if (tool.stat(m.a, at) != null) return at;
            }
        }
        var dirs = mem.tokenizeAny(u8, try m.value("VPATH"), " \t:");
        while (dirs.next()) |d| {
            const at = short(try tool.join(m.a, d, name));
            if (tool.stat(m.a, at) != null) return at;
        }
        return name;
    }

    fn can(m: *Make, name: S, deep: usize) Error!bool {
        if (m.files.get(name)) |f| if (f.known or f.phony) return true;
        if (tool.stat(m.a, try m.place(name)) != null) return true;
        return deep != 0 and try m.implicit(name, deep - 1) != null;
    }

    fn implicit(m: *Make, name: S, deep: usize) Error!?Found {
        // A chain is only looked for where no rule gives the file at once.
        for (0..deep + 1) |more| {
            var best: ?Found = null;
            for (m.patterns.items) |p| {
                for (p.targets) |target| {
                    // Without a slash in the pattern, the folder is put aside.
                    const slash = if (mem.findScalar(u8, target, '/') == null)
                        (if (mem.findScalarLast(u8, name, '/')) |i| i + 1 else 0)
                    else
                        0;
                    const s = stem(target, name[slash..]) orelse continue;
                    if (s.len == 0 or best != null and best.?.stem.len <= s.len + slash) continue;
                    if (more != 0 and eql(target, "%")) continue;
                    const needs = try m.a.alloc(S, p.needs.len);
                    const good = for (needs, p.needs) |*to, n| {
                        const full = try fill(m.a, n, s);
                        to.* = if (mem.findScalar(u8, n, '%') != null)
                            try mem.concat(m.a, u8, &.{ name[0..slash], full })
                        else
                            full;
                        if (eql(to.*, name) or !try m.can(to.*, more)) break false;
                    } else true;
                    if (!good) continue;
                    const first = try m.a.alloc(S, p.first.len);
                    for (first, p.first) |*to, n| to.* = try fill(m.a, n, s);
                    best = .{
                        .needs = needs,
                        .first = first,
                        .recipe = p.recipe,
                        .stem = try mem.concat(m.a, u8, &.{ name[0..slash], s }),
                    };
                }
            }
            if (best != null) return best;
        }
        return null;
    }

    /// Whether the target is newer now than what was made before it.
    fn update(m: *Make, name: S, by: S) Error!bool {
        const f = try m.entry(name);
        switch (f.state) {
            .new => {},
            .busy => {
                tool.put(
                    2,
                    try fmt.allocPrint(m.a, "make: Circular {s} <- {s} dependency dropped.\n", .{ by, name }),
                ) catch {};
                return false;
            },
            .same => return false,
            .made => return true,
        }
        f.state = .busy;
        errdefer f.state = .new;
        var scope: Scope = .empty;
        for (f.assigns.items) |x| {
            if (x.op.len > 1 and x.op[0] == ':') {
                if (m.vars.get(x.name)) |v| if (v.origin == .line) continue;
                try scope.put(m.a, x.name, .{ .text = x.text, .simple = true });
            } else if (eql(x.op, "+=") and !scope.contains(x.name)) {
                const v = m.find(x.name) orelse Value{ .text = "" };
                if (v.origin == .line) continue;
                try scope.put(m.a, x.name, v);
                try m.assign(&scope, x.name, x.op, x.text, .file);
            } else try m.assign(&scope, x.name, x.op, x.text, .file);
        }
        try m.scopes.append(m.a, &scope);
        defer _ = m.scopes.pop();
        var made = false;
        if (f.double.items.len != 0) {
            for (f.double.items) |d| {
                made = try m.remake(name, f, d.needs, d.first, d.recipe, "", d.needs.len == 0) or made;
            }
        } else {
            var recipe = f.recipe;
            var needs = f.needs.items;
            var first = f.first.items;
            var stem_ = f.stem;
            if (recipe == null and !f.phony) {
                if (try m.implicit(name, 3)) |x| {
                    recipe = x.recipe;
                    needs = try mem.concat(m.a, S, &.{ x.needs, needs });
                    first = try mem.concat(m.a, S, &.{ x.first, first });
                    stem_ = x.stem;
                }
            }
            if (recipe == null and !f.known and !f.phony and tool.stat(m.a, try m.place(name)) == null) {
                m.file = "";
                return if (by.len == 0)
                    m.fail("No rule to make target '{s}'", .{name})
                else
                    m.fail("No rule to make target '{s}', needed by '{s}'", .{ name, by });
            }
            made = try m.remake(name, f, needs, first, recipe, stem_, false);
        }
        f.state = if (made) .made else .same;
        return made;
    }

    fn remake(
        m: *Make,
        name: S,
        f: *File,
        needs: []const S,
        first: []const S,
        recipe: ?Recipe,
        stem_: S,
        always: bool,
    ) Error!bool {
        const a = m.a;
        for (first) |n| _ = try m.update(n, name);
        const where = if (f.phony) name else try m.place(name);
        const old = if (f.phony) null else m.time(where);
        var stale = old == null or always or m.always;
        var all: ArrayList(S) = .empty;
        var unique: ArrayList(S) = .empty;
        var newer: ArrayList(S) = .empty;
        var seen: std.StringHashMapUnmanaged(void) = .empty;
        for (needs) |n| {
            const made = try m.update(n, name);
            const at = try m.place(n);
            try all.append(a, at);
            const again = (try seen.getOrPut(a, at)).found_existing;
            if (!again) try unique.append(a, at);
            const when = m.time(at);
            if (made or old == null or when == null or when.? > old.?) {
                if (!again) try newer.append(a, at);
                stale = true;
            }
        }
        if (!stale) return false;
        const r = recipe orelse return old == null or newer.items.len != 0;
        var scope: Scope = .empty;
        const target = if (old != null) where else name;
        const texts = [_]struct { S, S }{
            .{ "@", target },
            .{ "<", if (all.items.len == 0) "" else all.items[0] },
            .{ "^", try mem.join(a, " ", unique.items) },
            .{ "+", try mem.join(a, " ", all.items) },
            .{ "?", try mem.join(a, " ", newer.items) },
            .{ "*", if (stem_.len != 0) stem_ else name[0 .. dotOf(name) orelse name.len] },
            .{ "|", try mem.join(a, " ", first) },
        };
        for (texts) |x| try scope.put(a, x[0], .{ .text = x[1], .simple = true, .origin = .automatic });
        try m.scopes.append(a, &scope);
        defer _ = m.scopes.pop();
        m.line = r.line;
        for (r.lines) |raw| {
            // An expansion of several lines is that many commands.
            var lines = mem.splitScalar(u8, try m.expand(raw), '\n');
            var pending: ArrayList(u8) = .empty;
            while (lines.next()) |part| {
                try pending.appendSlice(a, part);
                if (mem.endsWith(u8, part, "\\") and lines.peek() != null) {
                    try pending.append(a, '\n');
                    continue;
                }
                defer pending = .empty;
                var line: S = mem.trimStart(u8, pending.items, blanks);
                var quiet = m.silent;
                var skip = m.ignore;
                var must = false;
                while (line.len != 0) : (line = mem.trimStart(u8, line[1..], blanks)) switch (line[0]) {
                    '@' => quiet = true,
                    '-' => skip = true,
                    '+' => must = true,
                    else => break,
                };
                if (line.len == 0) continue;
                m.ran = true;
                if (!quiet or m.dry) try m.t.out.print(a, "{s}\n", .{line});
                if (m.dry and !must and mem.find(u8, raw, "$(MAKE)") == null) continue;
                try m.t.out.flush();
                const code = try m.start(line, null);
                if (code == 0) continue;
                tool.put(
                    2,
                    try fmt.allocPrint(a, "make: {s}[{s}] Error {d}{s}\n", .{
                        if (skip) "" else "*** ",       name, code,
                        if (skip) " (ignored)" else "",
                    }),
                ) catch {};
                if (!skip) return error.Failed;
            }
        }
        const now = if (f.phony) null else m.time(target);
        return now == null or old == null or now.? != old.?;
    }
};

const defaults = [_][2]S{
    .{ "CC", "cc" },
    .{ "CXX", "c++" },
    .{ "AR", "ar" },
    .{ "ARFLAGS", "rv" },
    .{ "AS", "as" },
    .{ "LD", "ld" },
    .{ "CPP", "$(CC) -E" },
    .{ "RM", "rm -f" },
    .{ "MAKE", "make" },
    .{ "COMPILE.c", "$(CC) $(CFLAGS) $(CPPFLAGS) $(TARGET_ARCH) -c" },
    .{ "COMPILE.cc", "$(CXX) $(CXXFLAGS) $(CPPFLAGS) $(TARGET_ARCH) -c" },
    .{ "COMPILE.cpp", "$(COMPILE.cc)" },
    .{ "COMPILE.S", "$(CC) $(ASFLAGS) $(CPPFLAGS) $(TARGET_MACH) -c" },
    .{ "COMPILE.s", "$(AS) $(ASFLAGS) $(TARGET_MACH)" },
    .{ "LINK.o", "$(CC) $(LDFLAGS) $(TARGET_ARCH)" },
    .{ "LINK.c", "$(CC) $(CFLAGS) $(CPPFLAGS) $(LDFLAGS) $(TARGET_ARCH)" },
    .{ "LINK.cc", "$(CXX) $(CXXFLAGS) $(CPPFLAGS) $(LDFLAGS) $(TARGET_ARCH)" },
    .{ "OUTPUT_OPTION", "-o $@" },
    .{ shell_name, "/bin/sh" },
    .{ "MAKE_VERSION", "4.4.1" },
    .{ "MAKE_COMMAND", "make" },
};

const rules = [_][3]S{
    .{ object_pattern, "%.c", "$(COMPILE.c) $(OUTPUT_OPTION) $<" },
    .{ object_pattern, "%.cc", "$(COMPILE.cc) $(OUTPUT_OPTION) $<" },
    .{ object_pattern, "%.cpp", "$(COMPILE.cpp) $(OUTPUT_OPTION) $<" },
    .{ object_pattern, "%.S", "$(COMPILE.S) -o $@ $<" },
    .{ object_pattern, "%.s", "$(COMPILE.s) -o $@ $<" },
    .{ "%", object_pattern, "$(LINK.o) $^ $(LOADLIBES) $(LDLIBS) -o $@" },
    .{ "%", "%.c", "$(LINK.c) $^ $(LOADLIBES) $(LDLIBS) -o $@" },
    .{ "%", "%.cc", "$(LINK.cc) $^ $(LOADLIBES) $(LDLIBS) -o $@" },
};

const Options = struct {
    files: ArrayList(S) = .empty,
    goals: ArrayList(S) = .empty,
    given: ArrayList([2]S) = .empty,
    dirs: ArrayList(S) = .empty,
    shape: ArrayList(u8) = .empty,
    said: bool = false,

    fn take(o: *Options, t: *tool.Tool, args: []const S, inherited: bool) Error!void {
        const a = t.a;
        var i: usize = 0;
        while (i < args.len) : (i += 1) {
            const w = args[i];
            if (mem.findScalar(u8, w, '=')) |at| {
                if (w[0] != '-' and at != 0) {
                    const colon = w[at - 1] == ':';
                    try o.given.append(a, .{ w[0 .. at - @intFromBool(colon)], w[at + 1 ..] });
                    continue;
                }
            }
            if (w.len < 2 or w[0] != '-') {
                if (!inherited) try o.goals.append(a, w);
                continue;
            }
            if (starts(u8, w, "--")) {
                const long = [_]struct { S, u8 }{
                    .{ "--silent", 's' },      .{ "--quiet", 's' },         .{ "--keep-going", 'k' },
                    .{ "--dry-run", 'n' },     .{ "--ignore-errors", 'i' }, .{ "--no-builtin-rules", 'r' },
                    .{ "--always-make", 'B' },
                };
                const x = for (long) |l| {
                    if (eql(l[0], w)) break l[1];
                } else {
                    if (eql(w, "--") or
                        starts(u8, w, "--jobserver") or
                        starts(u8, w, "--jobs") or
                        eql(w, "--no-print-directory") or
                        eql(w, "--print-directory") or
                        starts(u8, w, "--output-sync") or
                        starts(u8, w, "--warn"))
                    {
                        continue;
                    }
                    if (starts(u8, w, "--directory=")) {
                        try o.dirs.append(a, w["--directory=".len..]);
                        continue;
                    }
                    return t.unsupported("the option {s}", .{w});
                };
                try o.shape.append(a, x);
                continue;
            }
            var n: usize = 1;
            while (n < w.len) : (n += 1) switch (w[n]) {
                's', 'k', 'n', 'i', 'r', 'R', 'B', 'e' => |x| if (mem.findScalar(u8, o.shape.items, x) == null)
                    try o.shape.append(a, x),
                'w' => {},
                'j', 'l' => {
                    // One job at a time, whatever is asked for.
                    if (n + 1 == w.len and i + 1 < args.len and ascii.isDigit(args[i + 1][0])) i += 1;
                    while (n + 1 < w.len and (ascii.isDigit(w[n + 1]) or w[n + 1] == '.')) n += 1;
                },
                'f', 'C', 'I', 'O' => |x| {
                    const v = if (n + 1 < w.len) w[n + 1 ..] else blk: {
                        if (x == 'O') break :blk "";
                        i += 1;
                        if (i == args.len) return error.Usage;
                        break :blk args[i];
                    };
                    if (x == 'I') return t.unsupported("the option -I", .{});
                    if (x == 'f') try o.files.append(a, v) else if (x == 'C') try o.dirs.append(a, v);
                    break;
                },
                'v' => {
                    try t.out.add(a, "GNU Make 4.4.1\n");
                    o.said = true;
                },
                else => return t.unsupported("the option -{c}", .{w[n]}),
            };
        }
    }
};

pub fn run(t: *tool.Tool) tool.Error!u8 {
    return go(t) catch |err| if (err == error.Failed) {
        try t.out.flush();
        return 2;
    } else @as(tool.Error, @errorCast(err));
}

fn go(t: *tool.Tool) Error!u8 {
    const a = t.a;
    var o: Options = .{};
    if (t.env.get(make_flags)) |flags| {
        var all: ArrayList(S) = .empty;
        var i: usize = 0;
        while (i < flags.len) {
            while (i < flags.len and flags[i] == ' ') i += 1;
            var w: ArrayList(u8) = .empty;
            while (i < flags.len and flags[i] != ' ') : (i += 1) {
                if (flags[i] == '\\' and i + 1 < flags.len) i += 1;
                try w.append(a, flags[i]);
            }
            if (w.items.len == 0) break;
            // The first word may be the letters alone.
            if (all.items.len == 0 and w.items[0] != '-' and mem.findScalar(u8, w.items, '=') == null) {
                try w.insert(a, 0, '-');
            }
            try all.append(a, w.items);
        }
        try o.take(t, all.items, true);
    }
    try o.take(t, t.args, false);
    if (o.said) return 0;
    for (o.dirs.items) |d| {
        if (c.chdir(tool.z(a, d)) != 0) {
            t.say("*** {s}: {s}.  Stop.", .{ d, tool.reason() });
            return 2;
        }
    }
    // The first time what the files need may make a file that they include.
    for (0..4) |turn| {
        var m: Make = .{ .t = t, .a = a, .given = o.given.items, .shape = o.shape.items };
        for (o.shape.items) |x| switch (x) {
            's' => m.silent = true,
            'k' => m.keep = true,
            'n' => m.dry = true,
            'i' => m.ignore = true,
            'B' => m.always = true,
            'r', 'R' => m.no_rules = true,
            'e' => return t.unsupported("the option -e", .{}),
            else => {},
        };
        for (defaults) |d| try m.vars.put(a, d[0], .{ .text = d[1], .origin = .default });
        try m.vars.put(a, "MAKELEVEL", .{ .text = "0", .origin = .environment });
        for (t.env.keys(), t.env.values()) |k, v| {
            if (!eql(k, shell_name) and !eql(k, make_flags)) {
                try m.vars.put(a, k, .{ .text = v, .origin = .environment, .exported = true });
            }
        }
        var buffer: [4096]u8 = undefined;
        if (c.getcwd(&buffer, buffer.len)) |p| {
            try m.vars.put(a, "CURDIR", .{
                .text = try a.dupe(u8, mem.span(@as([*:0]u8, @ptrCast(p)))),
                .simple = true,
            });
        }
        try m.vars.put(a, make_flags, .{ .text = o.shape.items, .simple = true });
        try m.vars.put(a, "MAKECMDGOALS", .{ .text = try mem.join(a, " ", o.goals.items), .simple = true });
        for (o.given.items) |v| try m.vars.put(a, v[0], .{ .text = v[1], .origin = .line });
        if (!m.no_rules) {
            try m.suffixes.appendSlice(a, &.{ ".o", ".c", ".cc", ".cpp", ".S", ".s", ".a", ".h", ".sh" });
            for (rules) |r| {
                try m.patterns.append(a, .{
                    .targets = try a.dupe(S, r[0..1]),
                    .needs = try a.dupe(S, r[1..2]),
                    .first = &.{},
                    .recipe = .{ .lines = try a.dupe(S, r[2..3]), .line = 0 },
                    .given = true,
                });
            }
        }
        if (o.files.items.len == 0) {
            const found = for ([_]S{ "GNUmakefile", "makefile", "Makefile" }) |name| {
                if (try m.load(name)) break true;
            } else false;
            if (!found and o.goals.items.len == 0) return m.fail("No targets specified and no makefile found", .{});
        } else for (o.files.items) |name| if (!try m.load(name)) return m.fail("{s}: {s}", .{ name, tool.reason() });
        m.file = "";
        var again = false;
        // A makefile is made even when the rest is only shown.
        const dry = m.dry;
        m.dry = false;
        for (m.read_.items) |name| {
            if (m.files.get(short_(name))) |f| {
                if (f.known and f.recipe != null and !f.phony) {
                    if (try m.update(short_(name), "")) again = true;
                }
            }
        }
        for (m.missing.items) |name| {
            if (try m.update(short_(name), "")) again = true;
        }
        m.dry = dry;
        if (again and turn < 3) continue;
        if (again) return t.unsupported("a makefile that is made again each time", .{});
        const goals = if (o.goals.items.len != 0) o.goals.items else blk: {
            const all = mem.trim(u8, try m.value(".DEFAULT_GOAL"), blanks);
            const goal = if (all.len != 0) all else m.goal orelse return m.fail("No targets", .{});
            break :blk try a.dupe(S, &.{goal});
        };
        var code: u8 = 0;
        for (goals) |goal| {
            m.ran = false;
            const made = m.update(short_(goal), "") catch |err| {
                if (err != error.Failed or !m.keep) return err;
                code = 2;
                continue;
            };
            if (m.ran or m.silent) continue;
            const done = !made and m.files.get(short_(goal)).?.recipe != null;
            if (done) {
                try t.out.print(a, "make: '{s}' is up to date.\n", .{goal});
            } else {
                try t.out.print(a, "make: Nothing to be done for '{s}'.\n", .{goal});
            }
        }
        return code;
    }
    unreachable;
}

fn short_(name: S) S {
    return Make.short(name);
}
