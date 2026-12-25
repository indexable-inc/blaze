//! `awk`, as POSIX has it. `config.status` writes the programs that make every configured file, so arrays, `getline`,
//! `split` and the string functions matter more than speed. The order of `for (k in a)` is that of first use.
const std = @import("std");
const tool = @import("tool.zig");
const regex = @import("regex.zig");
const Tool = tool.Tool;
const S = tool.S;
const A = tool.A;
const Error = tool.Error;
const eql = tool.eql;
const ArrayList = std.ArrayList;
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;
const array_hash_map = std.array_hash_map;
const ascii = std.ascii;
const fmt = std.fmt;
const mem = std.mem;

const Value = union(enum) {
    unset,
    text: S,
    number: f64,
    /// Came from the input and looks like a number, so it compares as one.
    both: struct { text: S, number: f64 },
};

const Array = array_hash_map.String(Value);

const Op = enum {
    add,
    sub,
    mul,
    div,
    mod,
    pow,
    less,
    less_equal,
    equal,
    not_equal,
    more,
    more_equal,
    match,
    no_match,
    @"and",
    @"or",
    join,
    in,
};

const Expr = union(enum) {
    number: f64,
    text: S,
    /// Alone it means `$0 ~ /re/`.
    re: regex.Regex,
    name: usize,
    local: usize,
    field: *const Expr,
    item: struct { array: *const Expr, key: *const Expr },
    group: *const Expr,
    not: *const Expr,
    minus: *const Expr,
    plus: *const Expr,
    two: struct { op: Op, l: *const Expr, r: *const Expr },
    choose: struct { *const Expr, *const Expr, *const Expr },
    set: struct { op: ?Op, to: *const Expr, from: *const Expr },
    step: struct { to: *const Expr, by: f64, before: bool },
    call: struct { name: Builtin, args: []const *const Expr },
    user: struct { name: S, args: []const *const Expr },
    getline: struct { to: ?*const Expr, file: ?*const Expr, command: ?*const Expr },
    /// Of `(i, j) in a`.
    keys: []const *const Expr,
};

const Builtin = enum {
    length,
    substr,
    index,
    split,
    sub,
    gsub,
    match,
    sprintf,
    tolower,
    toupper,
    system,
    close,
    int,
    sqrt,
    exp,
    log,
    sin,
    cos,
    atan2,
    rand,
    srand,
    fflush,
};

const Stmt = union(enum) {
    block: []const Stmt,
    expr: *const Expr,
    print: Print,
    printf: Print,
    @"if": struct { of: *const Expr, then: *const Stmt, other: ?*const Stmt },
    @"while": struct { of: ?*const Expr, body: *const Stmt, step: ?*const Stmt, first: bool },
    each: struct { name: *const Expr, array: *const Expr, body: *const Stmt },
    next,
    nextfile,
    exit: ?*const Expr,
    @"return": ?*const Expr,
    @"break",
    @"continue",
    delete: struct { array: *const Expr, key: ?*const Expr },
};

const Print = struct { args: []const *const Expr, to: ?*const Expr = null, how: enum { write, append, pipe } = .write };

const Rule = struct { from: ?*const Expr, to: ?*const Expr, body: ?Stmt, open: bool = false };
const Function = struct { args: []const S, body: Stmt = undefined };

const Token = union(enum) {
    end,
    newline,
    number: f64,
    text: S,
    re: S,
    name: S,
    call: S,
    builtin: Builtin,
    word: Word,
    sign: S,
};
const Word = enum {
    BEGIN,
    END,
    function,
    func,
    @"if",
    @"else",
    @"while",
    @"for",
    do,
    @"break",
    @"continue",
    next,
    nextfile,
    exit,
    @"return",
    delete,
    in,
    getline,
    print,
    printf,
};

const specials = [_]S{
    "NF",      "NR",   "FNR",    "FS",      "OFS",     "ORS",  "RS",   "FILENAME", "SUBSEP",
    "CONVFMT", "OFMT", "RSTART", "RLENGTH", "ENVIRON", "ARGC", "ARGV",
};

fn special(comptime name: S) usize {
    return comptime for (specials, 0..) |s, i| {
        if (eql(s, name)) break i;
    } else unreachable;
}

const Parser = struct {
    t: *Tool,
    a: A,
    src: S,
    at: usize = 0,
    now: Token = .newline,
    names: *array_hash_map.String(void),
    functions: StringHashMapUnmanaged(Function) = .empty,
    locals: []const S = &.{},
    begin: ArrayList(Stmt) = .empty,
    end: ArrayList(Stmt) = .empty,
    rules: ArrayList(Rule) = .empty,
    /// `>` writes and `in` belongs to a `for`, where these are set.
    no_more: bool = false,
    no_in: bool = false,

    fn bad(p: *Parser, what: S) Error {
        const line = 1 + mem.count(u8, p.src[0..@min(p.at, p.src.len)], "\n");
        p.t.say("syntax error in line {d}: {s}", .{ line, what });
        return error.Usage;
    }

    fn step(p: *Parser) Error!void {
        const before = p.now;
        p.now = try p.token(before);
    }

    fn token(p: *Parser, before: Token) Error!Token {
        const src = p.src;
        while (p.at < src.len) : (p.at += 1) switch (src[p.at]) {
            ' ', '\t', '\r' => {},
            '\\' => if (p.at + 1 < src.len and src[p.at + 1] == '\n') {
                p.at += 1;
            } else return p.bad("a backslash"),
            '#' => while (p.at + 1 < src.len and src[p.at + 1] != '\n') {
                p.at += 1;
            },
            else => break,
        };
        if (p.at >= src.len) return .end;
        const start = p.at;
        const c = src[start];
        if (c == '\n') {
            p.at += 1;
            return .newline;
        }
        if (ascii.isDigit(c) or c == '.' and start + 1 < src.len and ascii.isDigit(src[start + 1])) {
            const n = numberLength(src[start..]);
            p.at += n;
            return .{ .number = fmt.parseFloat(f64, src[start..p.at]) catch return p.bad("a number") };
        }
        if (ascii.isAlphabetic(c) or c == '_') {
            while (p.at < src.len and (ascii.isAlphanumeric(src[p.at]) or src[p.at] == '_')) p.at += 1;
            const name = src[start..p.at];
            if (std.meta.stringToEnum(Word, name)) |w| return .{ .word = w };
            if (std.meta.stringToEnum(Builtin, name)) |b| return .{ .builtin = b };
            return if (p.at < src.len and src[p.at] == '(') .{ .call = name } else .{ .name = name };
        }
        if (c == '"') return .{ .text = try p.string() };
        if (c == '/') {
            const divides = switch (before) {
                .number, .text, .re, .name, .builtin => true,
                .sign => |s| eql(s, ")") or eql(s, "]") or eql(s, "$") or eql(s, "++") or eql(s, "--"),
                else => false,
            };
            if (!divides) {
                var bracket = false;
                p.at += 1;
                while (p.at < src.len and src[p.at] != '\n') : (p.at += 1) switch (src[p.at]) {
                    '\\' => p.at += 1,
                    '[' => if (!bracket) {
                        bracket = true;
                        if (p.at + 1 < src.len and src[p.at + 1] == '^') p.at += 1;
                        if (p.at + 1 < src.len and src[p.at + 1] == ']') p.at += 1;
                    },
                    ']' => bracket = false,
                    '/' => if (!bracket) {
                        p.at += 1;
                        return .{ .re = try mem.replaceOwned(u8, p.a, src[start + 1 .. p.at - 1], "\\/", "/") };
                    },
                    else => {},
                };
                return p.bad("a pattern without an end");
            }
        }
        for ([_]S{
            "**=", "++", "--", "+=", "-=", "*=", "/=", "%=", "^=", "**", "==", "<=", ">=", "!=", ">>",
            "&&",  "||", "!~",
        }) |s| {
            if (mem.startsWith(u8, src[start..], s)) {
                p.at += s.len;
                return .{ .sign = if (eql(s, "**")) "^" else if (eql(s, "**=")) "^=" else s };
            }
        }
        if (mem.findScalar(u8, "{}()[];,+-*/%^!<>~?:=$|", c) == null) return p.bad("an unknown character");
        p.at += 1;
        return .{ .sign = src[start..p.at] };
    }

    fn string(p: *Parser) Error!S {
        const start = p.at + 1;
        p.at = start;
        while (p.at < p.src.len and p.src[p.at] != '"') : (p.at += 1) {
            if (p.src[p.at] == '\n') return p.bad("a string without an end");
            if (p.src[p.at] == '\\') p.at += 1;
        }
        if (p.at >= p.src.len) return p.bad("a string without an end");
        p.at += 1;
        return unescape(p.a, p.src[start .. p.at - 1]);
    }

    fn is(p: *const Parser, sign: S) bool {
        return p.now == .sign and eql(p.now.sign, sign);
    }

    fn isWord(p: *const Parser, w: Word) bool {
        return p.now == .word and p.now.word == w;
    }

    fn take(p: *Parser, sign: S) Error!bool {
        if (!p.is(sign)) return false;
        try p.step();
        return true;
    }

    fn want(p: *Parser, sign: S) Error!void {
        if (!try p.take(sign)) return p.bad(sign);
    }

    fn lines(p: *Parser) Error!void {
        while (p.now == .newline) try p.step();
    }

    fn separators(p: *Parser) Error!void {
        while (p.now == .newline or p.is(";")) try p.step();
    }

    fn new(p: *Parser, e: Expr) Error!*const Expr {
        const to = try p.a.create(Expr);
        to.* = e;
        return to;
    }

    fn program(p: *Parser) Error!void {
        try p.step();
        try p.separators();
        while (p.now != .end) : (try p.separators()) {
            if (p.isWord(.BEGIN) or p.isWord(.END)) {
                const list = if (p.isWord(.BEGIN)) &p.begin else &p.end;
                try p.step();
                try list.append(p.a, try p.block());
            } else if (p.isWord(.function) or p.isWord(.func)) {
                try p.function();
            } else {
                var rule: Rule = .{ .from = null, .to = null, .body = null };
                if (!p.is("{")) {
                    rule.from = try p.expr();
                    if (try p.take(",")) {
                        try p.lines();
                        rule.to = try p.expr();
                    }
                }
                if (p.is("{")) rule.body = try p.block();
                try p.rules.append(p.a, rule);
            }
        }
    }

    fn function(p: *Parser) Error!void {
        try p.step();
        const name = switch (p.now) {
            .call, .name => |n| n,
            else => return p.bad("the name of a function"),
        };
        try p.step();
        try p.want("(");
        var args: ArrayList(S) = .empty;
        while (p.now == .name) {
            try args.append(p.a, p.now.name);
            try p.step();
            if (!try p.take(",")) break;
            try p.lines();
        }
        try p.want(")");
        try p.lines();
        p.locals = args.items;
        const body = try p.block();
        p.locals = &.{};
        try p.functions.put(p.a, name, .{ .args = args.items, .body = body });
    }

    fn block(p: *Parser) Error!Stmt {
        try p.want("{");
        var list: ArrayList(Stmt) = .empty;
        try p.separators();
        while (!p.is("}")) : (try p.separators()) {
            if (p.now == .end) return p.bad("no }");
            try list.append(p.a, try p.stmt());
        }
        try p.step();
        return .{ .block = list.items };
    }

    fn inner(p: *Parser) Error!*const Stmt {
        try p.lines();
        const to = try p.a.create(Stmt);
        to.* = if (try p.take(";")) .{ .block = &.{} } else try p.stmt();
        return to;
    }

    /// The end of a simple statement. A `}` stays.
    fn ends(p: *Parser) Error!void {
        if (p.now == .newline or p.is(";")) return p.step();
        if (p.is("}") or p.now == .end) return;
        return p.bad("no end of a statement");
    }

    fn stmt(p: *Parser) Error!Stmt {
        if (p.is("{")) return p.block();
        if (p.now == .word) switch (p.now.word) {
            .@"if" => {
                try p.step();
                try p.want("(");
                const of = try p.expr();
                try p.want(")");
                const then = try p.inner();
                const at = p.at;
                const now = p.now;
                try p.separators();
                if (!p.isWord(.@"else")) {
                    p.at = at;
                    p.now = now;
                    return .{ .@"if" = .{ .of = of, .then = then, .other = null } };
                }
                try p.step();
                return .{ .@"if" = .{ .of = of, .then = then, .other = try p.inner() } };
            },
            .@"while" => {
                try p.step();
                try p.want("(");
                const of = try p.expr();
                try p.want(")");
                return .{ .@"while" = .{ .of = of, .body = try p.inner(), .step = null, .first = false } };
            },
            .do => {
                try p.step();
                const again = try p.inner();
                try p.separators();
                if (!p.isWord(.@"while")) return p.bad("no while");
                try p.step();
                try p.want("(");
                const of = try p.expr();
                try p.want(")");
                try p.ends();
                return .{ .@"while" = .{ .of = of, .body = again, .step = null, .first = true } };
            },
            .@"for" => return p.loop(),
            else => {},
        };
        const s = try p.simple();
        try p.ends();
        return s;
    }

    fn loop(p: *Parser) Error!Stmt {
        try p.step();
        try p.want("(");
        var first: ?Stmt = null;
        if (!p.is(";")) {
            p.no_in = true;
            first = try p.simple();
            p.no_in = false;
            if (p.isWord(.in)) {
                try p.step();
                const array = try p.variable();
                try p.want(")");
                return .{ .each = .{ .name = first.?.expr, .array = array, .body = try p.inner() } };
            }
        }
        try p.want(";");
        try p.lines();
        const of = if (p.is(";")) null else try p.expr();
        try p.want(";");
        try p.lines();
        var last: ?*const Stmt = null;
        if (!p.is(")")) {
            const to = try p.a.create(Stmt);
            to.* = try p.simple();
            last = to;
        }
        try p.want(")");
        const whole: Stmt = .{ .@"while" = .{ .of = of, .body = try p.inner(), .step = last, .first = false } };
        return if (first) |f| .{ .block = try p.a.dupe(Stmt, &.{ f, whole }) } else whole;
    }

    fn finished(p: *const Parser) bool {
        return p.now == .newline or p.now == .end or p.is(";") or p.is("}");
    }

    fn simple(p: *Parser) Error!Stmt {
        if (p.now == .word) {
            const w = p.now.word;
            switch (w) {
                .next, .nextfile, .@"break", .@"continue" => {
                    try p.step();
                    return switch (w) {
                        .next => .next,
                        .nextfile => .nextfile,
                        .@"break" => .@"break",
                        else => .@"continue",
                    };
                },
                .exit, .@"return" => {
                    try p.step();
                    const of = if (p.finished()) null else try p.expr();
                    return if (w == .exit) .{ .exit = of } else .{ .@"return" = of };
                },
                .delete => {
                    try p.step();
                    const array = try p.variable();
                    if (!p.is("[")) return .{ .delete = .{ .array = array, .key = null } };
                    return .{ .delete = .{ .array = array, .key = try p.key() } };
                },
                .print, .printf => return p.print(w == .printf),
                else => {},
            }
        }
        return .{ .expr = try p.expr() };
    }

    fn print(p: *Parser, format: bool) Error!Stmt {
        try p.step();
        var out: Print = .{ .args = &.{} };
        p.no_more = true;
        if (!p.finished() and !p.is(">") and !p.is(">>") and !p.is("|")) {
            var args: ArrayList(*const Expr) = .empty;
            try args.append(p.a, try p.expr());
            while (try p.take(",")) {
                try p.lines();
                try args.append(p.a, try p.expr());
            }
            // `print (a, b) > "file"`
            if (args.items.len == 1 and args.items[0].* == .keys) {
                out.args = args.items[0].keys;
            } else {
                out.args = args.items;
            }
        }
        if (p.is(">") or p.is(">>") or p.is("|")) {
            out.how = if (p.is(">")) .write else if (p.is("|")) .pipe else .append;
            try p.step();
            out.to = try p.joined(false);
        }
        p.no_more = false;
        return if (format) .{ .printf = out } else .{ .print = out };
    }

    fn variable(p: *Parser) Error!*const Expr {
        if (p.now != .name) return p.bad("the name of an array");
        const name = p.now.name;
        try p.step();
        return p.named(name);
    }

    fn named(p: *Parser, name: S) Error!*const Expr {
        for (p.locals, 0..) |l, i| if (eql(l, name)) return p.new(.{ .local = i });
        const found = try p.names.getOrPut(p.a, name);
        return p.new(.{ .name = found.index });
    }

    fn key(p: *Parser) Error!*const Expr {
        try p.want("[");
        const more = p.no_more;
        const in = p.no_in;
        p.no_more = false;
        p.no_in = false;
        defer {
            p.no_more = more;
            p.no_in = in;
        }
        var list: ArrayList(*const Expr) = .empty;
        try list.append(p.a, try p.expr());
        while (try p.take(",")) try list.append(p.a, try p.expr());
        try p.want("]");
        return if (list.items.len == 1) list.items[0] else p.new(.{ .keys = list.items });
    }

    fn expr(p: *Parser) Error!*const Expr {
        const of = try p.either();
        if (try p.take("?")) {
            try p.lines();
            const yes = try p.expr();
            try p.lines();
            try p.want(":");
            try p.lines();
            return p.new(.{ .choose = .{ of, yes, try p.expr() } });
        }
        if (of.* == .name or of.* == .local or of.* == .field or of.* == .item) {
            for ([_]S{ "=", "+=", "-=", "*=", "/=", "%=", "^=" }, [_]?Op{
                null,
                .add,
                .sub,
                .mul,
                .div,
                .mod,
                .pow,
            }) |sign, op| {
                if (try p.take(sign)) {
                    try p.lines();
                    return p.new(.{ .set = .{ .op = op, .to = of, .from = try p.expr() } });
                }
            }
        }
        return of;
    }

    fn two(p: *Parser, op: Op, l: *const Expr, r: *const Expr) Error!*const Expr {
        return p.new(.{ .two = .{ .op = op, .l = l, .r = r } });
    }

    fn either(p: *Parser) Error!*const Expr {
        var l = try p.both();
        while (try p.take("||")) {
            try p.lines();
            l = try p.two(.@"or", l, try p.both());
        }
        return l;
    }

    fn both(p: *Parser) Error!*const Expr {
        var l = try p.member();
        while (try p.take("&&")) {
            try p.lines();
            l = try p.two(.@"and", l, try p.member());
        }
        return l;
    }

    fn member(p: *Parser) Error!*const Expr {
        var l = try p.matched();
        while (!p.no_in and p.isWord(.in)) {
            try p.step();
            l = try p.two(.in, l, try p.variable());
        }
        return l;
    }

    fn matched(p: *Parser) Error!*const Expr {
        var l = try p.compared();
        while (true) {
            const op: Op = if (try p.take("~")) .match else if (try p.take("!~")) .no_match else return l;
            l = try p.two(op, l, try p.compared());
        }
    }

    fn compared(p: *Parser) Error!*const Expr {
        const l = try p.joined(true);
        for ([_]S{ "<", "<=", "==", "!=", ">", ">=" }, [_]Op{
            .less,
            .less_equal,
            .equal,
            .not_equal,
            .more,
            .more_equal,
        }) |sign, op| {
            if (op == .more and p.no_more) continue;
            if (try p.take(sign)) return p.two(op, l, try p.joined(true));
        }
        return l;
    }

    fn joined(p: *Parser, pipes: bool) Error!*const Expr {
        var l = try p.sum();
        while (true) {
            const starts = switch (p.now) {
                .number, .text, .name, .call, .builtin => true,
                .sign => |s| eql(s, "$") or
                    eql(s, "!") or
                    eql(s, "(") or
                    eql(s, "-") or
                    eql(s, "+") or
                    eql(s, "++") or
                    eql(s, "--"),
                else => false,
            };
            if (starts) {
                l = try p.two(.join, l, try p.sum());
            } else if (pipes and p.is("|")) {
                const at = p.at;
                const now = p.now;
                try p.step();
                if (!p.isWord(.getline)) {
                    p.at = at;
                    p.now = now;
                    return l;
                }
                try p.step();
                l = try p.new(.{ .getline = .{ .command = l, .file = null, .to = try p.target() } });
            } else return l;
        }
    }

    fn target(p: *Parser) Error!?*const Expr {
        if (p.is("$") or p.now == .name) return try p.primary();
        return null;
    }

    fn sum(p: *Parser) Error!*const Expr {
        var l = try p.product();
        while (true) {
            const op: Op = if (p.is("+")) .add else if (p.is("-")) .sub else return l;
            try p.step();
            l = try p.two(op, l, try p.product());
        }
    }

    fn product(p: *Parser) Error!*const Expr {
        var l = try p.unary();
        while (true) {
            const op: Op = if (p.is("*")) .mul else if (p.is("/")) .div else if (p.is("%")) .mod else return l;
            try p.step();
            l = try p.two(op, l, try p.unary());
        }
    }

    fn unary(p: *Parser) Error!*const Expr {
        if (try p.take("!")) return p.new(.{ .not = try p.unary() });
        if (try p.take("-")) return p.new(.{ .minus = try p.unary() });
        if (try p.take("+")) return p.new(.{ .plus = try p.unary() });
        const l = try p.postfix();
        return if (try p.take("^")) p.two(.pow, l, try p.unary()) else l;
    }

    fn postfix(p: *Parser) Error!*const Expr {
        for ([_]S{ "++", "--" }, [_]f64{ 1, -1 }) |sign, by| {
            if (try p.take(sign)) return p.new(.{ .step = .{ .to = try p.primary(), .by = by, .before = true } });
        }
        const l = try p.primary();
        if (l.* == .name or l.* == .local or l.* == .field or l.* == .item) {
            for ([_]S{ "++", "--" }, [_]f64{ 1, -1 }) |sign, by| {
                if (try p.take(sign)) return p.new(.{ .step = .{ .to = l, .by = by, .before = false } });
            }
        }
        return l;
    }

    fn primary(p: *Parser) Error!*const Expr {
        const now = p.now;
        switch (now) {
            .number => |n| {
                try p.step();
                return p.new(.{ .number = n });
            },
            .text => |s| {
                try p.step();
                return p.new(.{ .text = s });
            },
            .re => |s| {
                try p.step();
                return p.new(.{ .re = try pattern(p.t, p.a, s) });
            },
            .name => |name| {
                try p.step();
                const v = try p.named(name);
                return if (p.is("[")) p.new(.{ .item = .{ .array = v, .key = try p.key() } }) else v;
            },
            .call => |name| {
                try p.step();
                return p.new(.{ .user = .{ .name = name, .args = try p.arguments() } });
            },
            .builtin => |b| {
                try p.step();
                return p.new(.{ .call = .{ .name = b, .args = if (p.is("(")) try p.arguments() else &.{} } });
            },
            .word => |w| if (w == .getline) {
                try p.step();
                const to = try p.target();
                const file = if (try p.take("<")) try p.postfix() else null;
                return p.new(.{ .getline = .{ .to = to, .file = file, .command = null } });
            },
            .sign => |s| {
                if (eql(s, "$")) {
                    try p.step();
                    return p.new(.{
                        .field = if (p.is("++") or p.is("--") or p.is("-")) try p.unary() else try p.primary(),
                    });
                }
                if (eql(s, "(")) {
                    const list = try p.arguments();
                    if (list.len == 0) return p.bad("()");
                    return p.new(if (list.len == 1) .{ .group = list[0] } else .{ .keys = list });
                }
                if (eql(s, "-") or eql(s, "+") or eql(s, "!")) return p.unary();
            },
            else => {},
        }
        return p.bad("no expression");
    }

    fn arguments(p: *Parser) Error![]const *const Expr {
        const more = p.no_more;
        const in = p.no_in;
        p.no_more = false;
        p.no_in = false;
        defer {
            p.no_more = more;
            p.no_in = in;
        }
        try p.want("(");
        try p.lines();
        var list: ArrayList(*const Expr) = .empty;
        while (!p.is(")")) {
            try list.append(p.a, try p.expr());
            try p.lines();
            if (!try p.take(",")) break;
            try p.lines();
        }
        // Not before the flags are back: the next token does not depend on them.
        try p.want(")");
        return list.items;
    }
};

pub fn unescape(a: A, text: S) Error!S {
    return @import("printf.zig").escapes(a, text, .awk);
}

fn pattern(t: *Tool, a: A, text: S) Error!regex.Regex {
    return regex.compile(a, text, .{ .extended = true, .escapes = .all }) catch |err| switch (err) {
        error.InvalidRegex => {
            t.say("bad pattern /{s}/", .{text});
            return error.Usage;
        },
        else => return err,
    };
}

fn numberLength(text: S) usize {
    var i: usize = 0;
    while (i < text.len and ascii.isDigit(text[i])) i += 1;
    const whole = i;
    if (i < text.len and text[i] == '.') {
        i += 1;
        while (i < text.len and ascii.isDigit(text[i])) i += 1;
        if (i == 1 and whole == 0) return 0;
    }
    if (i < text.len and (text[i] == 'e' or text[i] == 'E')) {
        var j = i + 1;
        if (j < text.len and (text[j] == '+' or text[j] == '-')) j += 1;
        const digits = j;
        while (j < text.len and ascii.isDigit(text[j])) j += 1;
        if (j != digits) i = j;
    }
    return i;
}

/// The number at the start of `text`, and whether nothing but blanks is around it.
fn parse(text: S) struct { f64, bool } {
    const t = mem.trimStart(u8, text, " \t\n\r");
    const sign = @intFromBool(t.len != 0 and (t[0] == '-' or t[0] == '+'));
    const n = numberLength(t[sign..]);
    if (n == 0) return .{ 0, false };
    const v = fmt.parseFloat(f64, t[sign..][0..n]) catch 0;
    return .{ if (t[0] == '-') -v else v, mem.trim(u8, t[sign + n ..], " \t\n\r").len == 0 };
}

const Jump = error{ Next, NextFile, Exit, Return, Break, Continue };
const Fault = Error || Jump;

const Reader = struct { text: S, at: usize = 0 };
const Writer = struct { out: tool.Out, pipe: bool };

const Machine = struct {
    t: *Tool,
    a: A,
    names: *array_hash_map.String(void),
    globals: []Value,
    arrays: []Array,
    functions: StringHashMapUnmanaged(Function),
    /// Of the function that runs.
    frame: []Slot = &.{},
    record: S = "",
    fields: ArrayList(Value) = .empty,
    split: bool = true,
    whole: bool = true,
    result: Value = .unset,
    code: u8 = 0,
    readers: StringHashMapUnmanaged(Reader) = .empty,
    writers: array_hash_map.String(Writer) = .empty,
    patterns: StringHashMapUnmanaged(regex.Regex) = .empty,
    args: []const S,
    next_arg: usize = 0,
    seen_file: bool = false,
    main: ?Reader = null,
    depth: usize = 0,

    const Slot = union(enum) { value: Value, array: *Array };

    fn text(m: *Machine, v: Value) Fault!S {
        return switch (v) {
            .unset => "",
            .text => |s| s,
            .both => |b| b.text,
            .number => |n| m.format(n, special("CONVFMT")),
        };
    }

    fn format(m: *Machine, n: f64, by: usize) Fault!S {
        if (n == @trunc(n) and @abs(n) < 1e30) return fmt.allocPrint(m.a, "{d}", .{n + 0});
        return @import("printf.zig").number(m.a, try m.text(m.globals[by]), n);
    }

    fn number(_: *Machine, v: Value) f64 {
        return switch (v) {
            .unset => 0,
            .number => |n| n,
            .both => |b| b.number,
            .text => |s| parse(s)[0],
        };
    }

    fn truth(v: Value) bool {
        return switch (v) {
            .unset => false,
            .number => |n| n != 0,
            .both => |b| b.number != 0,
            .text => |s| s.len != 0,
        };
    }

    /// A value of the input.
    fn given(s: S) Value {
        const n, const all = parse(s);
        return if (all) .{ .both = .{ .text = s, .number = n } } else .{ .text = s };
    }

    fn regexOf(m: *Machine, e: *const Expr) Fault!regex.Regex {
        if (e.* == .re) return e.re;
        return m.patternOf(try m.text(try m.eval(e)));
    }

    fn patternOf(m: *Machine, s: S) Fault!regex.Regex {
        if (m.patterns.get(s)) |re| return re;
        const re = try pattern(m.t, m.a, s);
        try m.patterns.put(m.a, s, re);
        return re;
    }

    fn found(m: *Machine, re: regex.Regex, s: S) Fault!bool {
        var caps: [1]?regex.Span = undefined;
        return re.search(m.t.a, s, 0, true, &caps);
    }

    fn cut(m: *Machine, s: S, by: S, out: *ArrayList(Value)) Fault!void {
        if (s.len == 0) return;
        if (eql(by, " ")) {
            var it = mem.tokenizeAny(u8, s, " \t\n");
            while (it.next()) |part| try out.append(m.a, given(part));
        } else if (by.len == 1 and by[0] != '\\') {
            var it = mem.splitScalar(u8, s, by[0]);
            while (it.next()) |part| try out.append(m.a, given(part));
        } else if (by.len == 0) {
            for (0..s.len) |i| try out.append(m.a, given(s[i .. i + 1]));
        } else {
            const re = try m.patternOf(by);
            var from: usize = 0;
            var at: usize = 0;
            var caps: [1]?regex.Span = undefined;
            while (at <= s.len and try re.search(m.t.a, s, at, true, &caps)) {
                const f = caps[0].?;
                if (f.from == f.to) {
                    at = f.to + 1;
                    continue;
                }
                try out.append(m.a, given(s[from..f.from]));
                from = f.to;
                at = from;
            }
            try out.append(m.a, given(s[from..]));
        }
    }

    fn setRecord(m: *Machine, s: S) void {
        m.record = s;
        m.split = false;
        m.whole = true;
    }

    fn need(m: *Machine) Fault!void {
        if (m.split) return;
        m.split = true;
        m.fields.clearRetainingCapacity();
        try m.cut(m.record, try m.text(m.globals[special("FS")]), &m.fields);
        m.globals[special("NF")] = .{ .number = @floatFromInt(m.fields.items.len) };
    }

    fn field(m: *Machine, i: usize) Fault!Value {
        if (i == 0) {
            if (!m.whole) {
                var out: ArrayList(u8) = .empty;
                const by = try m.text(m.globals[special("OFS")]);
                for (m.fields.items, 0..) |f, n| {
                    if (n != 0) try out.appendSlice(m.a, by);
                    try out.appendSlice(m.a, try m.text(f));
                }
                m.record = out.items;
                m.whole = true;
            }
            return given(m.record);
        }
        try m.need();
        return if (i <= m.fields.items.len) m.fields.items[i - 1] else .unset;
    }

    fn place(m: *Machine, n: f64) Fault!usize {
        if (n < 0 or n > 1e7 or n != n) {
            m.t.say("no field {d}", .{n});
            return error.Usage;
        }
        return @trunc(n);
    }

    fn resize(m: *Machine, n: usize) Fault!void {
        while (m.fields.items.len < n) try m.fields.append(m.a, .unset);
        m.fields.shrinkRetainingCapacity(n);
        m.globals[special("NF")] = .{ .number = @floatFromInt(n) };
        m.whole = false;
    }

    fn arrayOf(m: *Machine, e: *const Expr) Fault!*Array {
        switch (e.*) {
            .name => |i| return &m.arrays[i],
            .local => |i| switch (m.frame[i]) {
                .array => |to| return to,
                .value => {
                    const to = try m.a.create(Array);
                    to.* = .empty;
                    m.frame[i] = .{ .array = to };
                    return to;
                },
            },
            else => return error.Usage,
        }
    }

    fn keyOf(m: *Machine, e: *const Expr) Fault!S {
        if (e.* != .keys) return m.text(try m.eval(e));
        var out: ArrayList(u8) = .empty;
        for (e.keys, 0..) |one, i| {
            if (i != 0) try out.appendSlice(m.a, try m.text(m.globals[special("SUBSEP")]));
            try out.appendSlice(m.a, try m.text(try m.eval(one)));
        }
        return out.items;
    }

    fn assign(m: *Machine, to: *const Expr, v: Value) Fault!void {
        switch (to.*) {
            .name => |i| {
                if (i == special("NF")) {
                    try m.need();
                    return m.resize(try m.place(m.number(v)));
                }
                // The fields of this record are cut by the old one.
                if (i == special("FS")) try m.need();
                m.globals[i] = v;
            },
            .local => |i| m.frame[i] = .{ .value = v },
            .field => |of| {
                const i = try m.place(m.number(try m.eval(of)));
                if (i == 0) return m.setRecord(try m.text(v));
                try m.need();
                if (i > m.fields.items.len) try m.resize(i);
                m.fields.items[i - 1] = v;
                m.whole = false;
            },
            .item => |of| {
                const key = try m.keyOf(of.key);
                try (try m.arrayOf(of.array)).put(m.a, key, v);
            },
            .group => |of| return m.assign(of, v),
            else => return error.Usage,
        }
    }

    fn compare(m: *Machine, l: Value, r: Value) Fault!std.math.Order {
        if (l != .text and r != .text) return std.math.order(m.number(l), m.number(r));
        return mem.order(u8, try m.text(l), try m.text(r));
    }

    fn math(m: *Machine, op: Op, l: f64, r: f64) Fault!f64 {
        if ((op == .div or op == .mod) and r == 0) {
            m.t.say("division by zero", .{});
            return error.Usage;
        }
        return switch (op) {
            .add => l + r,
            .sub => l - r,
            .mul => l * r,
            .div => l / r,
            .mod => @rem(l, r),
            .pow => std.math.pow(f64, l, r),
            else => unreachable,
        };
    }

    fn yes(b: bool) Value {
        return .{ .number = @floatFromInt(@intFromBool(b)) };
    }

    fn eval(m: *Machine, e: *const Expr) Fault!Value {
        switch (e.*) {
            .number => |n| return .{ .number = n },
            .text => |s| return .{ .text = s },
            .re => |re| return yes(try m.found(re, try m.text(try m.field(0)))),
            .name => |i| {
                if (i == special("NF")) try m.need();
                return m.globals[i];
            },
            .local => |i| return if (m.frame[i] == .value) m.frame[i].value else error.Usage,
            .field => |of| return m.field(try m.place(m.number(try m.eval(of)))),
            .item => |of| {
                const key = try m.keyOf(of.key);
                const got = try (try m.arrayOf(of.array)).getOrPutValue(m.a, key, .unset);
                return got.value_ptr.*;
            },
            .group => |of| return m.eval(of),
            .not => |of| return yes(!truth(try m.eval(of))),
            .minus => |of| return .{ .number = -m.number(try m.eval(of)) },
            .plus => |of| return .{ .number = m.number(try m.eval(of)) },
            .choose => |c| return m.eval(if (truth(try m.eval(c[0]))) c[1] else c[2]),
            .set => |s| {
                var v = try m.eval(s.from);
                if (s.op) |op| v = .{ .number = try m.math(op, m.number(try m.eval(s.to)), m.number(v)) };
                try m.assign(s.to, v);
                return v;
            },
            .step => |s| {
                const old = m.number(try m.eval(s.to));
                try m.assign(s.to, .{ .number = old + s.by });
                return .{ .number = if (s.before) old + s.by else old };
            },
            .two => |b| return m.pair(b.op, b.l, b.r),
            .call => |c| return m.builtin(c.name, c.args),
            .user => |c| return m.call(c.name, c.args),
            .getline => |g| return m.getline(g.to, g.file, g.command),
            .keys => return .{ .text = try m.keyOf(e) },
        }
    }

    fn pair(m: *Machine, op: Op, le: *const Expr, re: *const Expr) Fault!Value {
        switch (op) {
            .@"and" => return yes(truth(try m.eval(le)) and truth(try m.eval(re))),
            .@"or" => return yes(truth(try m.eval(le)) or truth(try m.eval(re))),
            .in => {
                const key = try m.keyOf(le);
                return yes((try m.arrayOf(re)).contains(key));
            },
            .match, .no_match => {
                const s = try m.text(try m.eval(le));
                return yes(try m.found(try m.regexOf(re), s) == (op == .match));
            },
            else => {},
        }
        const l = try m.eval(le);
        const r = try m.eval(re);
        return switch (op) {
            .join => .{ .text = try mem.concat(m.a, u8, &.{ try m.text(l), try m.text(r) }) },
            .less => yes(try m.compare(l, r) == .lt),
            .less_equal => yes(try m.compare(l, r) != .gt),
            .equal => yes(try m.compare(l, r) == .eq),
            .not_equal => yes(try m.compare(l, r) != .eq),
            .more => yes(try m.compare(l, r) == .gt),
            .more_equal => yes(try m.compare(l, r) != .lt),
            else => .{ .number = try m.math(op, m.number(l), m.number(r)) },
        };
    }

    fn call(m: *Machine, name: S, args: []const *const Expr) Fault!Value {
        const f = m.functions.get(name) orelse {
            m.t.say("no function {s}", .{name});
            return error.Usage;
        };
        m.depth += 1;
        defer m.depth -= 1;
        if (args.len > f.args.len or m.depth > 1000) return error.Usage;
        const frame = try m.a.alloc(Slot, f.args.len);
        @memset(frame, .{ .value = .unset });
        for (args, frame[0..args.len]) |arg, *to| {
            to.* = switch (arg.*) {
                // An array goes by reference. A name that nothing used may become one.
                .name => |i| if (m.arrays[i].count() != 0 or m.globals[i] == .unset)
                    .{ .array = &m.arrays[i] }
                else
                    .{ .value = try m.eval(arg) },
                .local => |i| m.frame[i],
                else => .{ .value = try m.eval(arg) },
            };
            if (to.* == .array and to.array.count() == 0 and !usesArray(f.body, to - frame.ptr)) {
                to.* = .{ .value = .unset };
            }
        }
        const old = m.frame;
        m.frame = frame;
        defer m.frame = old;
        m.result = .unset;
        m.exec(&f.body) catch |err| if (err != error.Return) return err;
        defer m.result = .unset;
        return m.result;
    }

    fn getline(m: *Machine, to: ?*const Expr, file: ?*const Expr, command: ?*const Expr) Fault!Value {
        var line: S = undefined;
        if (file orelse command) |from| {
            const name = try m.text(try m.eval(from));
            const key = if (command != null) try mem.concat(m.a, u8, &.{ "|", name }) else name;
            const slot = try m.readers.getOrPut(m.a, key);
            if (!slot.found_existing) {
                slot.value_ptr.* = .{ .text = "" };
                if (command != null) {
                    var out: S = "";
                    const shell = m.t.shell orelse return m.t.unsupported("a command", .{});
                    try m.flush();
                    _ = try shell(m.t, name, null, &out);
                    slot.value_ptr.text = out;
                } else if (eql(name, "-")) {
                    slot.value_ptr.text = try m.t.read("-") orelse "";
                } else if (tool.open(m.a, name, .{})) |fd| {
                    defer _ = std.c.close(fd);
                    slot.value_ptr.text = tool.slurp(m.a, fd) catch "";
                } else {
                    _ = m.readers.remove(key);
                    return .{ .number = -1 };
                }
            }
            line = try m.cutRecord(slot.value_ptr) orelse return .{ .number = 0 };
        } else {
            line = try m.nextRecord() orelse return .{ .number = 0 };
        }
        if (command != null) m.count("NR");
        if (to) |t| try m.assign(t, given(line)) else m.setRecord(line);
        return .{ .number = 1 };
    }

    fn count(m: *Machine, comptime name: S) void {
        m.globals[special(name)] = .{ .number = m.number(m.globals[special(name)]) + 1 };
    }

    fn cutRecord(m: *Machine, r: *Reader) Fault!?S {
        const by = try m.text(m.globals[special("RS")]);
        if (by.len == 0) {
            while (r.at < r.text.len and r.text[r.at] == '\n') {
                r.at += 1;
            }
        }
        if (r.at >= r.text.len) return null;
        const start = r.at;
        if (by.len > 1) return m.t.unsupported("a pattern as RS", .{});
        const end = (if (by.len == 0)
            mem.findPos(u8, r.text, start, "\n\n")
        else
            mem.findScalarPos(u8, r.text, start, by[0])) orelse {
            r.at = r.text.len;
            return if (by.len == 0) mem.trimEnd(u8, r.text[start..], "\n") else r.text[start..];
        };
        r.at = end + 1;
        return r.text[start..end];
    }

    fn nextRecord(m: *Machine) Fault!?S {
        while (true) {
            if (m.main) |*r| {
                if (try m.cutRecord(r)) |line| {
                    m.count("NR");
                    m.count("FNR");
                    return line;
                }
                m.main = null;
            }
            const argc = try m.place(m.number(m.globals[special("ARGC")]));
            var name: ?S = null;
            while (m.next_arg + 1 < argc) {
                m.next_arg += 1;
                const arg = try m.text(m.arrays[special("ARGV")].get(try fmt.allocPrint(
                    m.a,
                    "{d}",
                    .{m.next_arg},
                )) orelse .unset);
                if (arg.len == 0) continue;
                if (try m.given_name(arg)) continue;
                name = arg;
                break;
            }
            if (name == null) {
                if (m.seen_file) return null;
                name = "-";
            }
            m.seen_file = true;
            m.globals[special("FILENAME")] = .{ .text = if (eql(name.?, "-")) "" else name.? };
            m.globals[special("FNR")] = .{ .number = 0 };
            m.main = .{ .text = try m.t.read(name.?) orelse {
                m.code = 2;
                return error.Exit;
            } };
        }
    }

    /// `name=value` among the files.
    fn given_name(m: *Machine, arg: S) Fault!bool {
        const at = mem.findScalar(u8, arg, '=') orelse return false;
        for (arg[0..at], 0..) |c, i| {
            if (!(ascii.isAlphabetic(c) or c == '_' or i != 0 and ascii.isDigit(c))) return false;
        }
        if (at == 0) return false;
        if (m.names.getIndex(arg[0..at])) |i| m.globals[i] = given(try unescape(m.a, arg[at + 1 ..]));
        return true;
    }

    fn builtin(m: *Machine, name: Builtin, args: []const *const Expr) Fault!Value {
        const least: usize, const most: usize = switch (name) {
            .length, .srand, .fflush => .{ 0, 1 },
            .rand => .{ 0, 0 },
            .substr, .split, .sub, .gsub => .{ 2, 3 },
            .index, .match, .atan2 => .{ 2, 2 },
            .sprintf => .{ 1, 1000 },
            else => .{ 1, 1 },
        };
        if (args.len < least or args.len > most) {
            m.t.say("{t}: wrong arguments", .{name});
            return error.Usage;
        }
        switch (name) {
            .length => {
                if (args.len == 0) return .{ .number = @floatFromInt((try m.text(try m.field(0))).len) };
                const array: ?*Array = switch (args[0].*) {
                    .name => |i| if (m.arrays[i].count() != 0) &m.arrays[i] else null,
                    .local => |i| if (m.frame[i] == .array) m.frame[i].array else null,
                    else => null,
                };
                if (array) |one| return .{ .number = @floatFromInt(one.count()) };
                return .{ .number = @floatFromInt((try m.text(try m.eval(args[0]))).len) };
            },
            .substr => {
                const s = try m.text(try m.eval(args[0]));
                const size: f64 = @floatFromInt(s.len);
                const from = @round(m.number(try m.eval(args[1])));
                const end = if (args.len == 3) from + @round(m.number(try m.eval(args[2]))) else size + 1;
                const l = @min(@max(from, 1), size + 1);
                const r = @min(@max(end, l), size + 1);
                return .{ .text = s[@as(usize, @trunc(l)) - 1 .. @as(usize, @trunc(r)) - 1] };
            },
            .index => {
                const s = try m.text(try m.eval(args[0]));
                const at = mem.find(u8, s, try m.text(try m.eval(args[1])));
                return .{ .number = if (at) |i| @floatFromInt(i + 1) else 0 };
            },
            .split => {
                const s = try m.text(try m.eval(args[0]));
                const by = if (args.len == 3)
                    (if (args[2].* == .re) null else try m.text(try m.eval(args[2])))
                else
                    try m.text(m.globals[special("FS")]);
                var parts: ArrayList(Value) = .empty;
                if (by) |b| try m.cut(s, b, &parts) else {
                    const key = "\x00the pattern of a split";
                    try m.patterns.put(m.a, key, args[2].re);
                    try m.cut(s, key, &parts);
                }
                const array = try m.arrayOf(args[1]);
                array.clearRetainingCapacity();
                for (parts.items, 1..) |v, i| try array.put(m.a, try fmt.allocPrint(m.a, "{d}", .{i}), v);
                return .{ .number = @floatFromInt(parts.items.len) };
            },
            .sub, .gsub => return m.replace(name == .gsub, args),
            .match => {
                const s = try m.text(try m.eval(args[0]));
                const re = try m.regexOf(args[1]);
                var caps: [1]?regex.Span = undefined;
                const at: f64, const size: f64 = if (try re.search(m.t.a, s, 0, true, &caps))
                    .{ @floatFromInt(caps[0].?.from + 1), @floatFromInt(caps[0].?.to - caps[0].?.from) }
                else
                    .{ 0, -1 };
                m.globals[special("RSTART")] = .{ .number = at };
                m.globals[special("RLENGTH")] = .{ .number = size };
                return .{ .number = at };
            },
            .sprintf => return .{ .text = try m.formatted(args) },
            .tolower => return .{ .text = try ascii.allocLowerString(m.a, try m.text(try m.eval(args[0]))) },
            .toupper => return .{ .text = try ascii.allocUpperString(m.a, try m.text(try m.eval(args[0]))) },
            .system => {
                const line = try m.text(try m.eval(args[0]));
                try m.flush();
                const shell = m.t.shell orelse return m.t.unsupported("system()", .{});
                return .{ .number = @floatFromInt(try shell(m.t, line, null, null)) };
            },
            .close => {
                const s = try m.text(try m.eval(args[0]));
                _ = m.readers.remove(s);
                _ = m.readers.remove(try mem.concat(m.a, u8, &.{ "|", s }));
                if (m.writers.fetchOrderedRemove(s)) |w| {
                    var writer = w.value;
                    return .{ .number = @floatFromInt(try m.closeWriter(s, &writer)) };
                }
                return .{ .number = 0 };
            },
            .fflush => {
                try m.flush();
                return .{ .number = 0 };
            },
            .int => return .{ .number = @trunc(m.number(try m.eval(args[0]))) },
            .sqrt => return .{ .number = @sqrt(m.number(try m.eval(args[0]))) },
            .exp => return .{ .number = @exp(m.number(try m.eval(args[0]))) },
            .log => return .{ .number = @log(m.number(try m.eval(args[0]))) },
            .sin => return .{ .number = @sin(m.number(try m.eval(args[0]))) },
            .cos => return .{ .number = @cos(m.number(try m.eval(args[0]))) },
            .atan2 => return .{ .number = std.math.atan2(
                m.number(try m.eval(args[0])),
                m.number(try m.eval(args[1])),
            ) },
            // No two of these agree between implementations.
            .rand, .srand => return m.t.unsupported("{t}()", .{name}),
        }
    }

    fn replace(m: *Machine, all: bool, args: []const *const Expr) Fault!Value {
        const zero: Expr = .{ .number = 0 };
        const record: Expr = .{ .field = &zero };
        const to = if (args.len == 3) args[2] else &record;
        const re = try m.regexOf(args[0]);
        const by = try m.text(try m.eval(args[1]));
        const s = try m.text(try m.eval(to));
        var out: ArrayList(u8) = .empty;
        var caps: [1]?regex.Span = undefined;
        var from: usize = 0;
        var kept: usize = 0;
        var n: usize = 0;
        while (from <= s.len and try re.search(m.t.a, s, from, true, &caps)) {
            const f = caps[0].?;
            if (f.from == f.to and f.from == kept and n != 0) {
                from = f.to + 1;
                continue;
            }
            n += 1;
            try out.appendSlice(m.a, s[kept..f.from]);
            var i: usize = 0;
            while (i < by.len) : (i += 1) {
                if (by[i] == '\\' and i + 1 < by.len and (by[i + 1] == '&' or by[i + 1] == '\\')) {
                    i += 1;
                    try out.append(m.a, by[i]);
                } else if (by[i] == '&') try out.appendSlice(m.a, s[f.from..f.to]) else try out.append(m.a, by[i]);
            }
            kept = f.to;
            if (!all) break;
            from = f.to + @intFromBool(f.from == f.to);
        }
        if (n == 0) return .{ .number = 0 };
        try out.appendSlice(m.a, s[kept..]);
        try m.assign(to, .{ .text = out.items });
        return .{ .number = @floatFromInt(n) };
    }

    fn formatted(m: *Machine, args: []const *const Expr) Fault!S {
        const how = try m.text(try m.eval(args[0]));
        const list = try m.a.alloc(@import("printf.zig").Arg, args.len - 1);
        for (list, args[1..]) |*to, arg| {
            const v = try m.eval(arg);
            to.* = .{ .text = try m.text(v), .number = m.number(v), .is_number = v == .number };
        }
        return @import("printf.zig").format(m.a, how, list) catch |err|
            if (err == error.Unsupported) m.t.unsupported("the format `{s}`", .{how}) else err;
    }

    fn write(m: *Machine, p: Print, s: S) Fault!void {
        const to = p.to orelse return m.t.out.add(m.t.a, s);
        const name = try m.text(try m.eval(to));
        if (p.how != .pipe and eql(name, "/dev/stdout")) return m.t.out.add(m.t.a, s);
        const slot = try m.writers.getOrPut(m.a, name);
        if (!slot.found_existing) {
            slot.value_ptr.* = .{ .pipe = p.how == .pipe, .out = .{ .fd = null } };
            if (p.how != .pipe) {
                slot.value_ptr.out.fd = if (eql(name, "/dev/stderr"))
                    2
                else
                    tool.open(m.a, name, .{
                        .ACCMODE = .WRONLY,
                        .CREAT = true,
                        .TRUNC = p.how == .write,
                        .APPEND = p.how == .append,
                    }) orelse {
                        m.t.say("{s}: {s}", .{ name, tool.reason() });
                        return error.Usage;
                    };
            }
        }
        try slot.value_ptr.out.add(m.a, s);
    }

    fn closeWriter(m: *Machine, name: S, w: *Writer) Fault!u8 {
        if (w.pipe) {
            try m.t.out.flush();
            const shell = m.t.shell orelse return m.t.unsupported("a pipe", .{});
            return shell(m.t, name, w.out.text.items, null);
        }
        try w.out.flush();
        if (w.out.fd.? > 2) _ = std.c.close(w.out.fd.?);
        return 0;
    }

    fn flush(m: *Machine) Fault!void {
        try m.t.out.flush();
        for (m.writers.values()) |*w| if (!w.pipe) try w.out.flush();
    }

    fn exec(m: *Machine, s: *const Stmt) Fault!void {
        switch (s.*) {
            .block => |list| for (list) |*one| try m.exec(one),
            .expr => |e| _ = try m.eval(e),
            .print => |p| {
                var out: ArrayList(u8) = .empty;
                if (p.args.len == 0) try out.appendSlice(m.a, try m.text(try m.field(0)));
                for (p.args, 0..) |arg, i| {
                    if (i != 0) try out.appendSlice(m.a, try m.text(m.globals[special("OFS")]));
                    const v = try m.eval(arg);
                    try out.appendSlice(
                        m.a,
                        if (v == .number) try m.format(v.number, special("OFMT")) else try m.text(v),
                    );
                }
                try out.appendSlice(m.a, try m.text(m.globals[special("ORS")]));
                try m.write(p, out.items);
            },
            .printf => |p| {
                if (p.args.len == 0) return error.Usage;
                try m.write(p, try m.formatted(p.args));
            },
            .@"if" => |i| if (truth(try m.eval(i.of))) try m.exec(i.then) else if (i.other) |other| try m.exec(other),
            .@"while" => |w| {
                var first = w.first;
                while (first or w.of == null or truth(try m.eval(w.of.?))) {
                    first = false;
                    m.exec(w.body) catch |err| switch (err) {
                        error.Break => break,
                        error.Continue => {},
                        else => return err,
                    };
                    if (w.step) |last| try m.exec(last);
                }
            },
            .each => |f| {
                const array = try m.arrayOf(f.array);
                for (try m.a.dupe(S, array.keys())) |key| {
                    if (!array.contains(key)) continue;
                    try m.assign(f.name, given(key));
                    m.exec(f.body) catch |err| switch (err) {
                        error.Break => break,
                        error.Continue => {},
                        else => return err,
                    };
                }
            },
            .next => return error.Next,
            .nextfile => return error.NextFile,
            .exit => |of| {
                if (of) |e| m.code = @truncate(@as(u64, @bitCast(@as(i64, @trunc(m.number(try m.eval(e)))))));
                return error.Exit;
            },
            .@"return" => |of| {
                m.result = if (of) |e| try m.eval(e) else .unset;
                return error.Return;
            },
            .@"break" => return error.Break,
            .@"continue" => return error.Continue,
            .delete => |d| {
                const array = try m.arrayOf(d.array);
                if (d.key) |key| _ = array.orderedRemove(try m.keyOf(key)) else array.clearRetainingCapacity();
            },
        }
    }

    fn records(m: *Machine, p: *Parser) Fault!void {
        for (p.begin.items) |*s| try m.exec(s);
        if (p.rules.items.len == 0 and p.end.items.len == 0) return;
        lines: while (try m.nextRecord()) |line| {
            m.setRecord(line);
            for (p.rules.items) |*rule| {
                if (rule.open) {
                    rule.open = !truth(try m.eval(rule.to.?));
                } else {
                    if (rule.from) |from| if (!truth(try m.eval(from))) continue;
                    if (rule.to) |to| rule.open = !truth(try m.eval(to));
                }
                const whole: Stmt = .{ .print = .{ .args = &.{} } };
                m.exec(if (rule.body) |*body| body else &whole) catch |err| switch (err) {
                    error.Next => continue :lines,
                    error.NextFile => {
                        m.main = null;
                        continue :lines;
                    },
                    else => return err,
                };
            }
        }
    }
};

/// Whether `body` uses its argument `i` as an array, so that an empty one is handed over as one.
fn usesArray(body: Stmt, i: usize) bool {
    return switch (body) {
        .block => |list| for (list) |s| {
            if (usesArray(s, i)) break true;
        } else false,
        .expr => |e| exprUses(e, i),
        .print, .printf => |p| anyUses(p.args, i) or (p.to != null and exprUses(p.to.?, i)),
        .@"if" => |s| exprUses(s.of, i) or usesArray(s.then.*, i) or (s.other != null and usesArray(s.other.?.*, i)),
        .@"while" => |s| (s.of != null and exprUses(s.of.?, i)) or
            usesArray(s.body.*, i) or
            (s.step != null and usesArray(s.step.?.*, i)),
        .each => |s| isLocal(s.array, i) or usesArray(s.body.*, i),
        .delete => |d| isLocal(d.array, i),
        .exit, .@"return" => |e| e != null and exprUses(e.?, i),
        .next, .nextfile, .@"break", .@"continue" => false,
    };
}

fn isLocal(e: *const Expr, i: usize) bool {
    return e.* == .local and e.local == i;
}

fn anyUses(list: []const *const Expr, i: usize) bool {
    return for (list) |e| {
        if (exprUses(e, i)) break true;
    } else false;
}

fn exprUses(e: *const Expr, i: usize) bool {
    return switch (e.*) {
        .number, .text, .re, .name, .local => false,
        .item => |x| isLocal(x.array, i) or exprUses(x.key, i),
        .field, .group, .not, .minus, .plus => |x| exprUses(x, i),
        .two => |x| (x.op == .in and isLocal(x.r, i)) or exprUses(x.l, i) or exprUses(x.r, i),
        .choose => |x| exprUses(x[0], i) or exprUses(x[1], i) or exprUses(x[2], i),
        .set => |x| exprUses(x.to, i) or exprUses(x.from, i),
        .step => |x| exprUses(x.to, i),
        .call => |x| (x.name == .split and isLocal(x.args[1], i)) or anyUses(x.args, i),
        // It may hand it on.
        .user => |x| anyUses(x.args, i) or for (x.args) |arg| {
            if (isLocal(arg, i)) break true;
        } else false,
        .getline => |x| for ([_]?*const Expr{ x.to, x.file, x.command }) |one| {
            if (one != null and exprUses(one.?, i)) break true;
        } else false,
        .keys => |list| anyUses(list, i),
    };
}

pub fn run(t: *Tool) Error!u8 {
    const a = t.a;
    var src: ?S = null;
    var sep: ?S = null;
    var sets: ArrayList(S) = .empty;
    var l: tool.Letters = .{ .args = t.args };
    while (l.next()) |c| switch (c) {
        'f' => {
            const more = try t.read(try l.value()) orelse return 2;
            src = if (src) |old| try mem.concat(a, u8, &.{ old, "\n", more }) else more;
        },
        'F' => sep = try l.value(),
        'v' => try sets.append(a, try l.value()),
        else => return t.unsupported("the option -{c}", .{c}),
    };
    var rest = l.left();
    if (src == null) {
        if (rest.len == 0) return error.Usage;
        src = rest[0];
        rest = rest[1..];
    }
    var names: array_hash_map.String(void) = .empty;
    for (specials) |name| try names.put(a, name, {});
    for (sets.items) |set| try names.put(a, set[0 .. mem.findScalar(u8, set, '=') orelse return error.Usage], {});
    var p: Parser = .{ .t = t, .a = a, .src = src.?, .names = &names };
    p.program() catch |err| return if (err == error.Usage) 2 else err;
    const n = names.count();
    var m: Machine = .{
        .t = t,
        .a = a,
        .names = &names,
        .globals = try a.alloc(Value, n),
        .arrays = try a.alloc(Array, n),
        .functions = p.functions,
        .args = rest,
    };
    @memset(m.globals, .unset);
    @memset(m.arrays, .empty);
    m.globals[special("FS")] = .{ .text = if (sep) |s| (if (eql(s, "t")) "\t" else try unescape(a, s)) else " " };
    m.globals[special("OFS")] = .{ .text = " " };
    m.globals[special("ORS")] = .{ .text = "\n" };
    m.globals[special("RS")] = .{ .text = "\n" };
    m.globals[special("SUBSEP")] = .{ .text = "\x1c" };
    m.globals[special("CONVFMT")] = .{ .text = "%.6g" };
    m.globals[special("OFMT")] = .{ .text = "%.6g" };
    m.globals[special("ARGC")] = .{ .number = @floatFromInt(rest.len + 1) };
    const argv = &m.arrays[special("ARGV")];
    try argv.put(a, "0", .{ .text = "awk" });
    for (rest, 1..) |arg, i| try argv.put(a, try fmt.allocPrint(a, "{d}", .{i}), Machine.given(arg));
    for (t.env.keys(), t.env.values()) |key, v| try m.arrays[special("ENVIRON")].put(a, key, Machine.given(v));
    var code: ?u8 = null;
    for (sets.items) |set| _ = m.given_name(set) catch return 2;
    m.records(&p) catch |err| switch (err) {
        error.Exit => {},
        error.Usage => code = 2,
        error.Next, error.NextFile, error.Return, error.Break, error.Continue => code = 2,
        else => |e| return e,
    };
    if (code == null) for (p.end.items) |*s| m.exec(s) catch |err| switch (err) {
        error.Exit => break,
        error.Usage, error.Next, error.NextFile, error.Return, error.Break, error.Continue => {
            code = 2;
            break;
        },
        else => |e| return e,
    };
    try t.out.flush();
    for (m.writers.keys(), m.writers.values()) |name, *w| _ = m.closeWriter(name, w) catch |err| switch (err) {
        error.Next, error.NextFile, error.Exit, error.Return, error.Break, error.Continue => unreachable,
        else => |e| return e,
    };
    return code orelse m.code;
}

test "base.awk gives what the Mac's awk gave" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    try @import("recorded.zig").check(&@import("recorded.zig").awk, "awk", run);
}
