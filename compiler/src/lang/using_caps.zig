//! Collect signatures before checking calls so recursion and forward references
//! have the same capability requirements. Scopes end at matched token indices.
const std = @import("std");
const lang = @import("mod.zig");
const Error = lang.Error;
const Allocator = std.mem.Allocator;
const Str = []const u8;
const Tokens = []const lang.Token;

const Binding = struct {
    name: Str,
    value: Str,
    name_index: usize,
};
const Clause = struct {
    bindings: []const Binding,
    body: usize,
};
const Scope = struct {
    bindings: []const Binding,
    end: usize,
    function: bool,
};
const Signature = struct {
    close: usize,
    clause: Clause,
};

fn at(t: Tokens, i: usize, s: Str) bool {
    return i < t.len and t[i].is(s);
}

fn parseClause(a: Allocator, src: Str, t: Tokens, keyword: usize, function: bool) Error!Clause {
    var bindings: std.ArrayList(Binding) = .empty;
    var i = keyword + 1;
    while (!at(t, i, "{")) {
        if (i >= t.len or !lang.isIdentStart(t[i].text[0]) or
            !at(t, i + 1, if (function) ":" else "=")) return error.InvalidBlazeSyntax;
        const name = t[i].text;
        for (bindings.items) |b| if (std.mem.eql(u8, b.name, name)) return error.DuplicateCapability;
        const first = i + 2;
        i = first;
        var angles: usize = 0;
        while (i < t.len) : (i += 1) {
            if (at(t, i, "(") or at(t, i, "[") or
                (!function and i == first and at(t, i, "{")))
            {
                i = try lang.match(t, i);
                continue;
            }
            if (at(t, i, "<") and (function or angles != 0 or at(t, i - 1, "::"))) angles += 1;
            if (at(t, i, ">")) angles -|= 1;
            if (at(t, i, ">>")) angles -|= 2;
            if (at(t, i, ";") or at(t, i, "}")) return error.InvalidBlazeSyntax;
            if (at(t, i, "{") or (angles == 0 and at(t, i, ","))) break;
        }
        if (i == first or i == t.len or angles != 0) return error.InvalidBlazeSyntax;
        try bindings.append(a, .{ .name = name, .value = src[t[first].start..t[i - 1].end], .name_index = first - 2 });
        if (at(t, i, ",")) i += 1;
    }
    if (bindings.items.len == 0) return error.InvalidBlazeSyntax;
    return .{ .bindings = bindings.items, .body = i };
}

fn require(scopes: []const Scope, name: Str) Error!void {
    var n = scopes.len;
    while (n != 0) {
        n -= 1;
        const scope = scopes[n];
        for (scope.bindings) |b| if (std.mem.eql(u8, b.name, name)) return;
        if (scope.function) break;
    }
    return error.MissingCapability;
}

fn separator(t: Tokens, close: usize) Str {
    return if (t[close - 1].is("(") or t[close - 1].is(",")) "" else ", ";
}

pub fn transform(gpa: Allocator, src: Str) Error!?[]u8 {
    if (std.mem.indexOf(u8, src, "using") == null and std.mem.indexOf(u8, src, "provide") == null) return null;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const t = try lang.tokenize(a, src);
    var functions: std.StringHashMapUnmanaged(Signature) = .empty;
    var bodies: std.AutoHashMapUnmanaged(usize, []const Binding) = .empty;
    for (t, 0..) |token, i| {
        if (!token.is("fn") or !at(t, i + 2, "(")) continue;
        const close = try lang.match(t, i + 2);
        var j = close + 1;
        while (j < t.len and !t[j].is(";")) : (j += 1) {
            if (t[j].is("{")) {
                try bodies.put(a, j, &.{});
                break;
            }
            if (t[j].is("using") and at(t, j + 2, ":")) {
                const clause = try parseClause(a, src, t, j, true);
                const name = t[i + 1].text;
                if (functions.contains(name)) return error.DuplicateCapability;
                try functions.put(a, name, .{ .close = close, .clause = clause });
                try bodies.put(a, clause.body, clause.bindings);
                break;
            }
        }
    }

    var scopes: std.ArrayList(Scope) = .empty;
    var calls: std.AutoHashMapUnmanaged(usize, []const Binding) = .empty;
    var providers: std.AutoHashMapUnmanaged(usize, []const Binding) = .empty;
    var next_binding: std.AutoHashMapUnmanaged(usize, Str) = .empty;
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(gpa);
    var cursor: usize = 0;
    for (t, 0..) |token, i| {
        if (scopes.getLastOrNull()) |s| {
            if (i == s.end) _ = scopes.pop();
        }
        if (bodies.get(i)) |bindings| {
            try scopes.append(a, .{ .bindings = bindings, .end = try lang.match(t, i), .function = true });
        }
        if (token.start < cursor) continue;
        if (token.is("provide") and at(t, i + 2, "=")) {
            const clause = try parseClause(a, src, t, i, false);
            try providers.put(a, clause.body, clause.bindings);
            for (clause.bindings[1..]) |binding| try next_binding.put(a, binding.name_index - 1, binding.name);
            try out.appendSlice(gpa, src[cursor..token.start]);
            try out.print(gpa, "{{ let __cap_{s} = ", .{clause.bindings[0].name});
            cursor = t[i + 3].start;
        } else if (next_binding.get(i)) |name| {
            try out.appendSlice(gpa, src[cursor..token.start]);
            try out.print(gpa, "; let __cap_{s} = ", .{name});
            cursor = t[i + 3].start;
        } else if (providers.get(i)) |bindings| {
            try scopes.append(a, .{ .bindings = bindings, .end = try lang.match(t, i), .function = false });
            try out.appendSlice(gpa, src[cursor..t[if (t[i - 1].is(",")) i - 2 else i - 1].end]);
            try out.appendSlice(gpa, "; ");
            cursor = token.end;
        } else if (calls.get(i)) |bindings| {
            try out.appendSlice(gpa, src[cursor..token.start]);
            for (bindings, 0..) |b, n| try out.print(gpa, "{s}__cap_{s}", .{ if (n == 0) separator(t, i) else ", ", b.name });
            cursor = token.start;
        } else if (at(t, i + 1, "(")) {
            const sig = functions.get(token.text) orelse continue;
            const bindings = sig.clause.bindings;
            if (i > 0 and t[i - 1].is("fn")) {
                if (sig.close != try lang.match(t, i + 1)) return error.DuplicateCapability;
                try out.appendSlice(gpa, src[cursor..t[sig.close].start]);
                for (bindings, 0..) |b, n| try out.print(gpa, "{s}__cap_{s}: {s}", .{ if (n == 0) separator(t, sig.close) else ", ", b.name, b.value });
                try out.appendSlice(gpa, src[t[sig.close].start..t[bindings[0].name_index - 1].start]);
                try out.appendSlice(gpa, "{ ");
                for (bindings) |b| try out.print(gpa, "let {s}: {s} = __cap_{s}; ", .{ b.name, b.value, b.name });
                cursor = t[sig.clause.body].end;
            } else {
                for (bindings) |b| try require(scopes.items, b.name);
                try calls.put(a, try lang.match(t, i + 1), bindings);
            }
        }
    }
    if (cursor == 0) return null;
    try out.appendSlice(gpa, src[cursor..]);
    return try out.toOwnedSlice(gpa);
}

test "nested calls forward in declaration order and provider scope ends at the closing brace" {
    const a = std.testing.allocator;
    const declarations =
        \\fn first(n: i64,) -> i64 using left: i64, right: i64 { second(n) }
        \\fn second(n: i64) -> i64 using right: i64, left: i64 { n + left - right }
    ;
    const output = (try transform(a, declarations ++
        \\fn main() -> i64 { provide left = 3, right = 4 { provide left = 5 { first(second(7)) } } }
    )) orelse return error.TestUnexpectedResult;
    defer a.free(output);
    try std.testing.expect(std.mem.find(u8, output, "first(second(7, __cap_right, __cap_left), __cap_left, __cap_right)") != null);
    try std.testing.expectError(error.MissingCapability, transform(a, declarations ++
        \\fn main() -> i64 { provide left = 3 { provide right = 2 { first(0); } second(0) } }
    ));
}
