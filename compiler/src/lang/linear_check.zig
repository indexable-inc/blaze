//! Structured control-flow analysis. Joins compare only reachable predecessors.
//! The input tokens remain immutable, so branch snapshots contain only bindings.
const std = @import("std");
const lang = @import("mod.zig");
const Error = lang.Error;
const Str = []const u8;
const Tokens = []const lang.Token;
const Allocator = std.mem.Allocator;
const State = enum { live, consumed };
const Binding = struct { name: Str, ty: Str, state: State = .live, receiver: bool = false };
const Flow = struct {
    vars: std.ArrayList(Binding) = .empty,
    reachable: bool = true,
    automatic: []const Str = &.{},

    fn lookup(f: Flow, name: Str) ?*Binding {
        var n = f.vars.items.len;
        while (n > 0) {
            n -= 1;
            const b = &f.vars.items[n];
            if (eq(b.name, name)) return b;
        }
        return null;
    }
    fn finish(f: *Flow, base: usize) Error!void {
        if (f.reachable) for (f.vars.items[base..]) |b| {
            if (b.ty.len > 0 and !b.receiver and b.state == .live) {
                for (f.automatic) |ty| {
                    if (eq(ty, b.ty)) break;
                } else return error.LinearNotConsumed;
            }
        };
        f.vars.shrinkRetainingCapacity(base);
    }
    fn join(f: *Flow, other: Flow) Error!void {
        if (!other.reachable) return;
        if (!f.reachable) {
            f.* = other;
            return;
        }
        for (f.vars.items, other.vars.items) |a, b| if (!a.receiver and a.state != b.state) return error.LinearBranchMismatch;
    }
};
const Signature = struct {
    name: Str,
    owner: Str,
    result: Str,
    params: []const Binding,
    body: Tokens,
};
fn eq(a: Str, b: Str) bool {
    return std.mem.eql(u8, a, b);
}
fn at(t: Tokens, i: usize, s: Str) bool {
    return i < t.len and t[i].is(s);
}
fn ident(t: Tokens, i: usize) Str {
    return if (i < t.len) t[i].text else "";
}
fn group(t: Tokens, i: usize) bool {
    return at(t, i, "(") or at(t, i, "{") or at(t, i, "[");
}
fn until(t: Tokens, delim: Str) Error!usize {
    var i: usize = 0;
    while (i < t.len and !t[i].is(delim)) : (i += 1) if (group(t, i) or (i > 0 and t[i - 1].is("::") and t[i].is("<"))) {
        i = try lang.match(t, i);
    };
    return i;
}

fn afterGenerics(t: Tokens, start: usize) Error!usize {
    return if (at(t, start, "<")) 1 + try lang.match(t, start) else start;
}

const Checker = struct {
    automatic: std.ArrayList(Str) = .empty,
    a: Allocator,
    types: std.ArrayList(Str) = .empty,
    funcs: std.ArrayList(Signature) = .empty,
    depth: usize = 0,

    fn linear(c: Checker, name: Str) Str {
        for (c.types.items) |ty| if (eq(name, ty)) return ty;
        return "";
    }
    fn collect(c: *Checker, t: Tokens) Error!void {
        var owner: Str = "";
        var end: usize = 0;
        var i: usize = 0;
        while (i < t.len) : (i += 1) {
            if (i >= end) owner = "";
            if (t[i].is("impl")) {
                const head = try afterGenerics(t, i + 1);
                const sep = try afterGenerics(t, head + 1);
                if (at(t, sep, "for") and at(t, head, "DropWith")) {
                    try c.automatic.append(c.a, ident(t, sep + 1));
                }
                if (at(t, sep, "{") or at(t, sep, "where")) {
                    owner = ident(t, head);
                    const brace = sep + try until(t[sep..], "{");
                    if (brace < t.len) end = try lang.match(t, brace);
                }
            }
            if (!t[i].is("fn")) continue;
            const paren = try afterGenerics(t, i + 2);
            if (!at(t, paren, "(")) continue;
            const close = try lang.match(t, paren);
            var p = t[paren + 1 .. close];
            var params: std.ArrayList(Binding) = .empty;
            while (p.len > 0) {
                var sep: usize = 0;
                while (sep < p.len and !p[sep].is(",")) {
                    if (group(p, sep)) {
                        sep = 1 + try lang.match(p, sep);
                    } else if (p[sep].is("<")) {
                        sep = try afterGenerics(p, sep);
                    } else sep += 1;
                }
                const arg = p[0..sep];
                const n = @as(usize, @intFromBool(at(arg, 0, "mut")));
                const self = at(arg, n, "self");
                const ty = if (self) c.linear(owner) else if (at(arg, n + 1, ":")) c.linear(ident(arg, n + 2)) else "";
                try params.append(c.a, .{ .name = ident(arg, n), .ty = ty, .receiver = self });
                if (sep == p.len) break;
                p = p[sep + 1 ..];
            }
            const ret = if (at(t, close + 1, "->")) ident(t, close + 2) else "";
            var open = close + 1;
            while (open < t.len and !t[open].is("{") and !t[open].is(";")) open += 1;
            if (open == t.len or t[open].is(";")) continue;
            const last = try lang.match(t, open);
            try c.funcs.append(c.a, .{ .name = t[i + 1].text, .owner = owner, .params = params.items, .result = if (eq(ret, "Self")) c.linear(owner) else c.linear(ret), .body = t[open + 1 .. last] });
            i = last;
        }
    }
    fn signature(c: Checker, name: Str, owner: Str) ?Signature {
        for (c.funcs.items) |s| if (eq(name, s.name) and eq(owner, s.owner)) return s;
        return null;
    }
    fn infer(c: Checker, f: Flow, expr: Tokens) Error!Str {
        var t = expr;
        while (at(t, 0, "(") and try lang.match(t, 0) == t.len - 1) t = t[1 .. t.len - 1];
        const name = ident(t, 0);
        if (t.len == 1) if (f.lookup(name)) |b| return b.ty;
        if (at(t, 1, "::") or at(t, 1, ".")) {
            const owner = if (f.lookup(name)) |b| b.ty else name;
            var ty = owner;
            var pos: usize = 1;
            // A constructor followed by a consuming method has the method's result.
            while (at(t, pos, ".") or at(t, pos, "::")) {
                const sig = c.signature(ident(t, pos + 1), ty) orelse return "";
                if (!at(t, pos + 2, "(")) return "";
                pos = 1 + try lang.match(t, pos + 2);
                ty = sig.result;
            }
            return if (pos == t.len) ty else "";
        }
        if (at(t, 1, "(")) if (c.signature(name, "")) |s| return s.result;
        return c.linear(name);
    }
    fn fork(c: Checker, f: Flow) Error!Flow {
        return .{ .vars = try f.vars.clone(c.a), .reachable = f.reachable, .automatic = f.automatic };
    }
    fn branch(c: *Checker, f: *Flow, t: Tokens, tail: bool) Error!usize {
        const open = 1 + try until(t[1..], "{");
        if (open == t.len) return error.InvalidBlazeSyntax;
        try c.walk(f, t[1..open], t[0].is("match"));
        const close = try lang.match(t, open);
        var next = close + 1;
        const body = t[open + 1 .. close];
        if (t[0].is("match")) {
            var arms = body;
            var merged: Flow = .{ .reachable = false };
            while (arms.len > 0) {
                const arrow = try until(arms, "=>");
                if (arrow == arms.len) return error.InvalidBlazeSyntax;
                const pattern = arms[0..arrow];
                arms = arms[arrow + 1 ..];
                const sep = if (at(arms, 0, "{")) 1 + try lang.match(arms, 0) else try until(arms, ",");
                var arm = try c.fork(f.*);
                // Payload bindings shadow outer names only in this arm.
                const base = arm.vars.items.len;
                for (pattern, 0..) |part, k| {
                    if (k > 0 and pattern[k - 1].is("::")) continue;
                    if (arm.lookup(part.text) != null) try arm.vars.append(c.a, .{ .name = part.text, .ty = "" });
                }
                try c.walk(&arm, arms[0..sep], tail and next == t.len);
                if (arm.reachable) arm.vars.shrinkRetainingCapacity(base);
                try merged.join(arm);
                arms = arms[sep..];
                if (at(arms, 0, ",")) arms = arms[1..];
            }
            f.* = merged;
        } else {
            var yes = try c.fork(f.*);
            const has_else = at(t, next, "else");
            if (has_else) {
                next += 1;
                if (at(t, next, "if")) {
                    c.depth += 1;
                    defer c.depth -= 1;
                    if (c.depth > 128) return error.InvalidBlazeSyntax;
                    next += try c.branch(f, t[next..], tail);
                } else {
                    if (!at(t, next, "{")) return error.InvalidBlazeSyntax;
                    const e = try lang.match(t, next);
                    try c.walk(f, t[next + 1 .. e], tail and e + 1 == t.len);
                    next = e + 1;
                }
            }
            try c.walk(&yes, body, tail and next == t.len);
            try f.join(yes);
        }
        return next;
    }
    fn walk(c: *Checker, f: *Flow, t: Tokens, tail: bool) Error!void {
        c.depth += 1;
        defer c.depth -= 1;
        if (c.depth > 128) return error.InvalidBlazeSyntax;
        const base = f.vars.items.len;
        var i: usize = 0;
        while (i < t.len and f.reachable) {
            const tok = t[i];
            if (tok.is("if") or tok.is("match") or tok.is("while")) {
                i += try c.branch(f, t[i..], tail);
                continue;
            }
            if (tok.is("return")) {
                const e = i + 1 + try until(t[i + 1 ..], ";");
                try c.walk(f, t[i + 1 .. e], true);
                try f.finish(0);
                f.reachable = false;
                return;
            }
            if (tok.is("let")) {
                const e = i + 1 + try until(t[i + 1 ..], ";");
                const n = i + 1 + @as(usize, @intFromBool(at(t, i + 1, "mut")));
                const pos = i + 1 + try until(t[i + 1 .. e], "=");
                if (pos < e and n < pos) {
                    const rhs = t[pos + 1 .. e];
                    // A destructuring move consumes the source without introducing
                    // a binding named after the constructor.
                    if (group(t, n) or at(t, n + 1, "{") or at(t, n + 1, "(")) {
                        try c.walk(f, rhs, true);
                        i = e;
                        continue;
                    }
                    const ty = if (at(t, n + 1, ":")) c.linear(ident(t, n + 2)) else try c.infer(f.*, rhs);
                    try c.walk(f, rhs, ty.len > 0);
                    try f.vars.append(c.a, .{ .name = t[n].text, .ty = ty });
                }
                i = e;
                continue;
            }
            if (group(t, i)) {
                const e = try lang.match(t, i);
                const inner = t[i + 1 .. e];
                // Macro payloads have their own grammar (e.g. matches! guards).
                if (i > 0 and t[i - 1].is("!")) {
                    i = e + 1;
                    continue;
                }
                if (tok.is("(") and i > 0 and lang.isIdentStart(t[i - 1].text[0])) {
                    const method = i >= 3 and t[i - 2].is(".");
                    const owner = if (method) (if (f.lookup(t[i - 3].text)) |b| b.ty else "") else if (i >= 3 and t[i - 2].is("::")) t[i - 3].text else "";
                    const sig = if (method and owner.len == 0) null else c.signature(t[i - 1].text, owner);
                    var k: usize = @intFromBool(method);
                    var args = inner;
                    while (args.len > 0) : (k += 1) {
                        const sep = try until(args, ",");
                        const takes = if (sig) |s| k < s.params.len and s.params[k].ty.len > 0 else true;
                        try c.walk(f, args[0..sep], takes);
                        if (sep == args.len) break;
                        args = args[sep + 1 ..];
                    }
                } else if ((tok.is("(") and try until(inner, ",") < inner.len) or (tok.is("{") and i > 0 and lang.isIdentStart(t[i - 1].text[0]) and !t[i - 1].is("else"))) {
                    // Tuple elements and struct fields move their values.
                    var fields = inner;
                    while (fields.len > 0) {
                        const sep = try until(fields, ",");
                        const start: usize = if (sep >= 2 and fields[1].is(":")) 2 else 0;
                        try c.walk(f, fields[start..sep], true);
                        if (sep == fields.len) break;
                        fields = fields[sep + 1 ..];
                    }
                } else try c.walk(f, inner, tail and e + 1 == t.len);
                i = e + 1;
                continue;
            }
            if (i == 0 or (!t[i - 1].is(".") and !t[i - 1].is("::"))) if (f.lookup(tok.text)) |b| {
                if (b.ty.len > 0) {
                    if (at(t, i + 1, "=")) {
                        const e = i + 2 + try until(t[i + 2 ..], ";");
                        try c.walk(f, t[i + 2 .. e], true);
                        if (!f.reachable) return;
                        const dst = f.lookup(tok.text) orelse return error.InvalidBlazeSyntax;
                        if (dst.state == .live) return error.LinearNotConsumed;
                        dst.state = .live;
                        i = e;
                        continue;
                    }
                    if (b.state == .consumed) return error.LinearUsedTwice;
                    if (at(t, i + 1, ".") and at(t, i + 3, "(")) {
                        if (c.signature(t[i + 2].text, b.ty)) |s| {
                            if (s.params.len > 0 and s.params[0].receiver) b.state = .consumed;
                        }
                    } else if (tail and i + 1 == t.len and (i == 0 or t[i - 1].is(";") or t[i - 1].is("}"))) b.state = .consumed;
                }
            };
            i += 1;
        }
        if (f.reachable) try f.finish(base);
    }
};

pub fn checkAndStrip(gpa: Allocator, src: Str) Error!?[]u8 {
    if (std.mem.indexOf(u8, src, "linear") == null) return null;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    var c: Checker = .{ .a = arena.allocator() };
    const t = try lang.codeTokens(c.a, src);
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(gpa);
    var start: usize = 0;
    for (t, 0..) |tok, i| {
        if (!tok.is("#") or !at(t, i + 1, "[") or !at(t, i + 2, "blaze") or !at(t, i + 3, "::") or !at(t, i + 4, "linear") or !at(t, i + 5, "]")) continue;
        var j = i + 6;
        if (at(t, j, "pub")) {
            j += 1;
            if (at(t, j, "(")) j = 1 + try lang.match(t, j);
        }
        // A marker on a generic parameter is not a nominal declaration.
        if (!at(t, j, "struct") and !at(t, j, "enum")) continue;
        if (j + 1 >= t.len) return error.InvalidBlazeSyntax;
        try c.types.append(c.a, t[j + 1].text);
        try out.appendSlice(gpa, src[start..tok.start]);
        start = t[i + 5].end;
    }
    if (start == 0) return null;
    try c.collect(t);
    for (c.funcs.items) |s| {
        var f: Flow = .{ .automatic = c.automatic.items };
        try f.vars.appendSlice(c.a, s.params);
        try c.walk(&f, s.body, true);
        try f.finish(0);
    }
    try out.appendSlice(gpa, src[start..]);
    return try out.toOwnedSlice(gpa);
}

test "linear control flow joins only reachable predecessors" {
    const a = std.testing.allocator;
    const prefix = "#[blaze::linear] pub struct T(i64); impl T { fn close(self) {} fn read(&self) {} } fn make() -> T { T(1) } fn take(x: T) { x.close(); } ";
    inline for (.{
        "fn f(b: bool) { let x = make(); if b { x.close(); return; } x.read(); take(x); }",
        "fn f(b: bool) { let x = make(); match b { true => x.close(), false => { let y = x; take(y); } } }",
        "fn f(x: T) -> T { let y = x; y }",
    }) |body| {
        const result = (try checkAndStrip(a, prefix ++ body)).?;
        defer a.free(result);
        try std.testing.expect(!std.mem.startsWith(u8, result, "#"));
    }
    try std.testing.expectError(error.LinearBranchMismatch, checkAndStrip(a, prefix ++ "fn f(x:T,b:bool){ match b { true => x.close(), false => x.read() } }"));
    try std.testing.expectError(error.LinearUsedTwice, checkAndStrip(a, prefix ++ "fn f(x:T){take(x); let n=x.0;}"));
    try std.testing.expectError(error.LinearNotConsumed, checkAndStrip(a, prefix ++ "fn f(x:T,b:bool){if b {return;} take(x);}"));
}
