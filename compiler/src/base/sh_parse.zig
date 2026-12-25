//! The grammar of the shell (POSIX, chapter 2), and what scripts use of bash, which macOS also has as its `sh`: `[[`, `function`, `+=`, `${!x}`, `${x//a/b}`, `${x:1:2}`, `$'\n'`.
//! The rest of bash is refused by name: a real `sh` may take it, and a script that asks for it must not get another
//! answer.
const std = @import("std");
const tool = @import("tool.zig");
const regex = @import("regex.zig");
const S = tool.S;
const A = tool.A;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const fmt = std.fmt;
const mem = std.mem;

pub const Word = []const Part;
pub const Part = struct {
    quoted: bool,
    kind: union(enum) { text: S, param: Param, command: List, math: Word },
};
pub const Op = enum {
    none,
    length,
    otherwise,
    assign,
    demand,
    instead,
    head,
    heads,
    tail,
    tails,
    swap,
    swap_all,
    swap_start,
    swap_end,
    slice,
};
/// `second`: what `swap` puts there, or the length of a `slice`. `named`: `${!name}`, the variable that `name` names.
pub const Param = struct {
    name: S,
    op: Op = .none,
    colon: bool = false,
    named: bool = false,
    word: Word = &.{},
    second: ?Word = null,
};

/// What stands in `[[ ]]`.
pub const Judge = union(enum) {
    not: *const Judge,
    both: [2]*const Judge,
    either: [2]*const Judge,
    /// `-f x`, or a word alone as `-n x`.
    one: struct { op: S, word: Word },
    two: struct { op: S, left: Word, right: Word },
};

pub const List = []const AndOr;
pub const AndOr = struct { first: Pipeline, rest: []const Next, background: bool };
pub const Next = struct { both: bool, pipeline: Pipeline };
pub const Pipeline = struct { not: bool, commands: []const Command };
pub const Assign = struct { name: S, value: Word, more: bool = false };
pub const Redirect = struct {
    fd: i32,
    kind: enum { in, out, more, both, dup, here },
    word: Word,
};
pub const Branch = struct { cond: List, body: List };
pub const Item = struct { patterns: []const Word, body: List };
pub const Command = struct {
    line: usize,
    redirects: []const Redirect = &.{},
    kind: union(enum) {
        simple: struct { assigns: []const Assign, words: []const Word },
        group: List,
        subshell: List,
        cond: struct { branches: []const Branch, last: List },
        loop: struct { until: bool, cond: List, body: List },
        each: struct { name: S, words: ?[]const Word, body: List },
        pick: struct { word: Word, items: []const Item },
        judge: *const Judge,
        /// `text` is its source from the parentheses on.
        function: struct { name: S, text: S, body: *const Command },
    },
};

pub const Error = error{ OutOfMemory, Syntax, Unsupported };

const Here = struct { to: *Word, end: S, quoted: bool, tabs: bool };

pub const Parser = struct {
    a: A,
    text: S,
    i: usize = 0,
    line: usize = 1,
    why: S = "",
    pending: ArrayList(Here) = .empty,

    /// The next line's commands, or null at the end.
    pub fn next(p: *Parser) Error!?List {
        try p.newlines();
        if (p.i == p.text.len) return null;
        const start = p.i;
        const got = try p.list(true);
        if (p.i == start) return p.bad();
        if (p.i < p.text.len) {
            if (p.text[p.i] != '\n') return p.bad();
            try p.newline();
        }
        return got;
    }

    fn bad(p: *Parser) Error {
        const end = mem.findScalarPos(u8, p.text, @min(p.i, p.text.len), '\n') orelse p.text.len;
        p.why = fmt.allocPrint(p.a, "line {d}: syntax error near `{s}`", .{
            p.line,
            p.text[@min(p.i, p.text.len)..@min(end, p.i + 40)],
        }) catch return error.OutOfMemory;
        return error.Syntax;
    }

    fn refuse(p: *Parser, what: S) Error {
        p.why = fmt.allocPrint(p.a, "line {d}: {s}", .{ p.line, what }) catch return error.OutOfMemory;
        return error.Unsupported;
    }

    fn at(p: *const Parser, n: usize) u8 {
        return if (p.i + n < p.text.len) p.text[p.i + n] else 0;
    }

    fn newline(p: *Parser) Error!void {
        p.i += 1;
        p.line += 1;
        const waiting = p.pending.items;
        p.pending = .empty;
        for (waiting) |h| {
            const line = p.line;
            var got: ArrayList(u8) = .empty;
            while (p.i < p.text.len) {
                const end = mem.findScalarPos(u8, p.text, p.i, '\n') orelse p.text.len;
                var one = p.text[p.i..end];
                if (h.tabs) one = mem.trimStart(u8, one, "\t");
                p.i = @min(end + 1, p.text.len);
                p.line += 1;
                if (tool.eql(one, h.end)) break;
                try got.appendSlice(p.a, one);
                try got.append(p.a, '\n');
            }
            if (h.quoted) {
                h.to.* = try p.a.dupe(Part, &.{.{ .quoted = true, .kind = .{ .text = got.items } }});
            } else {
                var inner: Parser = .{ .a = p.a, .text = got.items, .line = line };
                h.to.* = inner.parts(.here, true) catch |err| {
                    p.why = inner.why;
                    return err;
                };
            }
        }
    }

    fn newlines(p: *Parser) Error!void {
        while (true) {
            p.blank();
            if (p.at(0) != '\n') return;
            try p.newline();
        }
    }

    fn blank(p: *Parser) void {
        while (p.i < p.text.len) switch (p.text[p.i]) {
            ' ', '\t', '\r' => p.i += 1,
            '\\' => if (p.at(1) == '\n') {
                p.i += 2;
                p.line += 1;
            } else return,
            '#' => p.i = mem.findScalarPos(u8, p.text, p.i, '\n') orelse p.text.len,
            else => return,
        };
    }

    fn ends(c: u8) bool {
        return switch (c) {
            0, ' ', '\t', '\r', '\n', ';', '&', '|', '(', ')', '<', '>' => true,
            else => false,
        };
    }

    fn isNext(p: *const Parser, word: S) bool {
        return mem.startsWith(u8, p.text[p.i..], word) and ends(p.at(word.len));
    }

    fn take(p: *Parser, word: S) bool {
        p.blank();
        if (!p.isNext(word)) return false;
        p.i += word.len;
        return true;
    }

    fn expect(p: *Parser, word: S) Error!void {
        try p.newlines();
        if (!p.take(word)) return p.bad();
    }

    const closers = [_]S{ "then", "else", "elif", "fi", "do", "done", "esac", "}" };

    fn closes(p: *const Parser) bool {
        if (p.i == p.text.len or p.text[p.i] == ')' or (p.text[p.i] == ';' and p.at(1) == ';')) return true;
        for (closers) |w| if (p.isNext(w)) return true;
        return false;
    }

    fn list(p: *Parser, one_line: bool) Error!List {
        var out: ArrayList(AndOr) = .empty;
        while (true) {
            if (one_line) p.blank() else try p.newlines();
            if (p.closes() or p.at(0) == '\n') break;
            const first = try p.pipeline();
            var rest: ArrayList(Next) = .empty;
            while (true) {
                p.blank();
                const both = p.at(0) == '&' and p.at(1) == '&';
                if (!both and !(p.at(0) == '|' and p.at(1) == '|')) break;
                p.i += 2;
                try p.newlines();
                try rest.append(p.a, .{ .both = both, .pipeline = try p.pipeline() });
            }
            const c = p.at(0);
            const background = c == '&';
            try out.append(p.a, .{ .first = first, .rest = rest.items, .background = background });
            if (background or (c == ';' and p.at(1) != ';')) p.i += 1 else if (c != '\n' or one_line) break;
        }
        return out.items;
    }

    /// A list that must hold a command.
    fn body(p: *Parser) Error!List {
        const got = try p.list(false);
        return if (got.len == 0) p.bad() else got;
    }

    fn pipeline(p: *Parser) Error!Pipeline {
        var not = false;
        while (p.take("!")) not = !not;
        var out: ArrayList(Command) = .empty;
        while (true) {
            try out.append(p.a, try p.command());
            p.blank();
            if (p.at(0) != '|' or p.at(1) == '|') break;
            if (p.at(1) == '&') return p.refuse("`|&`");
            p.i += 1;
            try p.newlines();
        }
        return .{ .not = not, .commands = out.items };
    }

    fn command(p: *Parser) Error!Command {
        p.blank();
        var out: Command = .{ .line = p.line, .kind = undefined };
        if (p.at(0) == '(') {
            if (p.at(1) == '(') return p.refuse("`((`");
            p.i += 1;
            out.kind = .{ .subshell = try p.body() };
            try p.newlines();
            if (p.at(0) != ')') return p.bad();
            p.i += 1;
        } else if (p.take("{")) {
            out.kind = .{ .group = try p.body() };
            try p.expect("}");
        } else if (p.take("if")) {
            var branches: ArrayList(Branch) = .empty;
            var last: List = &.{};
            while (true) {
                const cond = try p.body();
                try p.expect("then");
                try branches.append(p.a, .{ .cond = cond, .body = try p.body() });
                try p.newlines();
                if (p.take("elif")) continue;
                if (p.take("else")) last = try p.body();
                try p.expect("fi");
                break;
            }
            out.kind = .{ .cond = .{ .branches = branches.items, .last = last } };
        } else if (p.isNext("while") or p.isNext("until")) {
            const until = p.at(0) == 'u';
            p.i += 5;
            const cond = try p.body();
            try p.expect("do");
            out.kind = .{ .loop = .{ .until = until, .cond = cond, .body = try p.body() } };
            try p.expect("done");
        } else if (p.take("for")) {
            p.blank();
            if (p.at(0) == '(') return p.refuse("`for ((`");
            const variable = p.name();
            if (variable.len == 0) return p.bad();
            var words: ?[]const Word = null;
            try p.newlines();
            if (p.take("in")) {
                var all: ArrayList(Word) = .empty;
                while (true) {
                    p.blank();
                    if (ends(p.at(0))) break;
                    try all.append(p.a, try p.parts(.word, false));
                }
                words = all.items;
            }
            p.blank();
            if (p.at(0) == ';') p.i += 1;
            try p.expect("do");
            out.kind = .{ .each = .{ .name = variable, .words = words, .body = try p.body() } };
            try p.expect("done");
        } else if (p.take("case")) {
            p.blank();
            const word = try p.parts(.word, false);
            try p.expect("in");
            var items: ArrayList(Item) = .empty;
            while (true) {
                try p.newlines();
                if (p.take("esac")) break;
                if (p.at(0) == '(') p.i += 1;
                var patterns: ArrayList(Word) = .empty;
                while (true) {
                    p.blank();
                    if (ends(p.at(0))) return p.bad();
                    try patterns.append(p.a, try p.parts(.word, false));
                    p.blank();
                    if (p.at(0) != '|') break;
                    p.i += 1;
                }
                if (p.at(0) != ')') return p.bad();
                p.i += 1;
                try items.append(p.a, .{ .patterns = patterns.items, .body = try p.list(false) });
                try p.newlines();
                if (p.at(0) == ';' and p.at(1) == ';') {
                    if (p.at(2) == '&') return p.refuse("`;;&`");
                    p.i += 2;
                } else if (!p.isNext("esac")) return p.bad();
            }
            out.kind = .{ .pick = .{ .word = word, .items = items.items } };
        } else if (p.take("[[")) {
            out.kind = .{ .judge = try p.judge(0) };
            try p.newlines();
            if (!p.take("]]")) return p.bad();
        } else if (p.take("function")) {
            p.blank();
            const start = p.i;
            while (!ends(p.at(0))) p.i += 1;
            const called = p.text[start..p.i];
            if (called.len == 0) return p.bad();
            p.blank();
            if (p.at(0) == '(') {
                p.i += 1;
                p.blank();
                if (p.at(0) != ')') return p.bad();
                p.i += 1;
            }
            return p.define(called, out.line);
        } else return p.simple();
        var redirects: ArrayList(Redirect) = .empty;
        while (try p.redirect()) |r| try redirects.append(p.a, r);
        out.redirects = redirects.items;
        return out;
    }

    fn define(p: *Parser, called: S, line: usize) Error!Command {
        try p.newlines();
        const start = p.i;
        const inner = try p.a.create(Command);
        inner.* = try p.command();
        return .{
            .line = line,
            .kind = .{ .function = .{ .name = called, .text = p.text[start..p.i], .body = inner } },
        };
    }

    /// `||` is level 0, `&&` level 1, and `!` and what stands alone level 2.
    fn judge(p: *Parser, level: usize) Error!*const Judge {
        const out = try p.a.create(Judge);
        if (level < 2) {
            var left = try p.judge(level + 1);
            while (true) {
                try p.newlines();
                const c: u8 = if (level == 0) '|' else '&';
                if (p.at(0) != c or p.at(1) != c) return left;
                p.i += 2;
                const pair: [2]*const Judge = .{ left, try p.judge(level + 1) };
                const more = try p.a.create(Judge);
                more.* = if (level == 0) .{ .either = pair } else .{ .both = pair };
                left = more;
            }
        }
        try p.newlines();
        if (p.take("!")) {
            out.* = .{ .not = try p.judge(2) };
            return out;
        }
        if (p.at(0) == '(') {
            p.i += 1;
            const inner = try p.judge(0);
            try p.newlines();
            if (p.at(0) != ')') return p.bad();
            p.i += 1;
            return inner;
        }
        if (p.at(0) == '-' and ascii.isAlphabetic(p.at(1)) and ends(p.at(2))) {
            const op = p.text[p.i..][0..2];
            const before = p.i;
            p.i += 2;
            p.blank();
            if (!p.isNext("]]") and !ends(p.at(0))) {
                out.* = .{ .one = .{ .op = op, .word = try p.parts(.word, false) } };
                return out;
            }
            p.i = before;
        }
        if (ends(p.at(0)) or p.isNext("]]")) return p.bad();
        const left = try p.parts(.word, false);
        p.blank();
        const op = for ([_]S{
            "==",
            "=~",
            "=",
            "!=",
            "<",
            ">",
            "-eq",
            "-ne",
            "-lt",
            "-le",
            "-gt",
            "-ge",
            "-nt",
            "-ot",
            "-ef",
        }) |op| {
            if (mem.startsWith(u8, p.text[p.i..], op) and (ends(p.at(op.len)) or op[0] == '<' or op[0] == '>')) {
                break op;
            }
        } else {
            out.* = .{ .one = .{ .op = "-n", .word = left } };
            return out;
        };
        p.i += op.len;
        p.blank();
        const pattern = tool.eql(op, "=~");
        if (ends(p.at(0)) and !(pattern and p.at(0) == '(')) return p.bad();
        out.* = .{ .two = .{ .op = op, .left = left, .right = try p.parts(if (pattern) .regex else .word, false) } };
        return out;
    }

    fn name(p: *Parser) S {
        const start = p.i;
        while (p.i < p.text.len and (isName(p.text[p.i]) or p.i > start and ascii.isDigit(p.text[p.i]))) p.i += 1;
        return p.text[start..p.i];
    }

    fn simple(p: *Parser) Error!Command {
        for ([_]S{ "select", "coproc" }) |w| if (p.isNext(w)) return p.refuse(try fmt.allocPrint(p.a, "`{s}`", .{w}));
        const line = p.line;
        var assigns: ArrayList(Assign) = .empty;
        var words: ArrayList(Word) = .empty;
        var redirects: ArrayList(Redirect) = .empty;
        while (true) {
            if (try p.redirect()) |r| {
                try redirects.append(p.a, r);
                continue;
            }
            if (ends(p.at(0))) break;
            if (words.items.len == 0) {
                const start = p.i;
                const to = p.name();
                const more = p.at(0) == '+' and p.at(1) == '=';
                if (to.len != 0 and (p.at(0) == '=' or more)) {
                    p.i += @as(usize, 1) + @intFromBool(more);
                    if (p.at(0) == '(') return p.refuse("an array");
                    try assigns.append(p.a, .{
                        .name = to,
                        .more = more,
                        .value = if (ends(p.at(0))) &.{} else try p.parts(.word, false),
                    });
                    continue;
                }
                if (to.len != 0 and assigns.items.len == 0 and redirects.items.len == 0) {
                    if (p.at(0) == '[' and mem.findScalarPos(u8, p.text, p.i, ']') != null) {
                        const end = mem.findScalarPos(u8, p.text, p.i, ']').?;
                        if (end + 1 < p.text.len and p.text[end + 1] == '=') return p.refuse("an array");
                    }
                    var q = p.i;
                    while (q < p.text.len and (p.text[q] == ' ' or p.text[q] == '\t')) q += 1;
                    if (q < p.text.len and p.text[q] == '(') {
                        q += 1;
                        while (q < p.text.len and (p.text[q] == ' ' or p.text[q] == '\t')) q += 1;
                        if (q == p.text.len or p.text[q] != ')') return p.bad();
                        p.i = q + 1;
                        return p.define(to, line);
                    }
                }
                p.i = start;
            }
            try words.append(p.a, try p.parts(.word, false));
        }
        if (assigns.items.len + words.items.len + redirects.items.len == 0) return p.bad();
        return .{
            .line = line,
            .redirects = redirects.items,
            .kind = .{ .simple = .{ .assigns = assigns.items, .words = words.items } },
        };
    }

    fn redirect(p: *Parser) Error!?Redirect {
        p.blank();
        var n: usize = 0;
        while (ascii.isDigit(p.at(n))) n += 1;
        const op = p.at(n);
        if (op != '<' and op != '>') return null;
        const fd: i32 = if (n == 0)
            @intFromBool(op == '>')
        else
            fmt.parseInt(i32, p.text[p.i..][0..n], 10) catch return p.bad();
        p.i += n + 1;
        const c = p.at(0);
        if (c == '(') return p.refuse("a process as a file");
        if (op == '<' and c == '<') {
            p.i += 1;
            if (p.at(0) == '<') return p.refuse("`<<<`");
            const tabs = p.at(0) == '-';
            if (tabs) p.i += 1;
            p.blank();
            var end: ArrayList(u8) = .empty;
            var quoted = false;
            for (try p.parts(.word, false)) |part| {
                if (part.kind != .text) return p.refuse("an expansion as the end of a here document");
                quoted = quoted or part.quoted;
                try end.appendSlice(p.a, part.kind.text);
            }
            const to = try p.a.create(Word);
            to.* = &.{};
            try p.pending.append(p.a, .{ .to = to, .end = end.items, .quoted = quoted, .tabs = tabs });
            // The body comes at the end of the line, so the word points to it.
            const part: Part = .{
                .quoted = true,
                .kind = .{ .param = .{ .name = "", .word = @as([*]const Part, @ptrCast(@alignCast(to)))[0..0] } },
            };
            return .{ .fd = fd, .kind = .here, .word = try p.a.dupe(Part, &.{part}) };
        }
        var out: Redirect = .{ .fd = fd, .kind = if (op == '<') .in else .out, .word = undefined };
        if (c == '&') {
            out.kind = .dup;
        } else if (c == '>') {
            out.kind = if (op == '<') .both else .more;
        } else if (c == '|') {} else {
            p.i -= 1;
        }
        p.i += 1;
        p.blank();
        if (ends(p.at(0))) return p.bad();
        out.word = try p.parts(.word, false);
        return out;
    }

    /// The text of a here document, read after its redirection was.
    pub fn here(r: Redirect) Word {
        const to: *const Word = @ptrCast(@alignCast(r.word[0].kind.param.word.ptr));
        return to.*;
    }

    /// `cut` ends at the `/` of a swap too, `slice` at a `:`, and `regex` where a blank stands outside of parentheses.
    const Mode = enum { word, quote, brace, cut, slice, regex, here };

    fn parts(p: *Parser, mode: Mode, quoted: bool) Error!Word {
        var out: ArrayList(Part) = .empty;
        var text: ArrayList(u8) = .empty;
        var deep: usize = 0;
        const Flush = struct {
            fn run(q: *Parser, to: *ArrayList(Part), from: *ArrayList(u8), is: bool) Error!void {
                if (from.items.len == 0) return;
                try to.append(q.a, .{ .quoted = is, .kind = .{ .text = from.items } });
                from.* = .empty;
            }
        };
        while (true) {
            if (p.i == p.text.len) {
                if (mode == .quote or mode == .brace or mode == .cut or mode == .slice) return p.bad();
                break;
            }
            const c = p.text[p.i];
            switch (mode) {
                .word => if (ends(c)) break,
                .quote => if (c == '"') break,
                .brace => if (c == '}') break,
                .cut => if (c == '}' or c == '/') break,
                .slice => if (c == '}' or c == ':') break,
                .regex => switch (c) {
                    '(' => deep += 1,
                    ')' => if (deep == 0) break else {
                        deep -= 1;
                    },
                    ' ', '\t', '\n' => if (deep == 0) break,
                    else => {},
                },
                .here => {},
            }
            if (c == '\n') p.line += 1;
            const inside = mode == .quote or mode == .here or quoted;
            switch (c) {
                '\\' => {
                    const x = p.at(1);
                    p.i += 2;
                    if (x == '\n') {
                        p.line += 1;
                    } else if (p.i > p.text.len) {
                        p.i = p.text.len;
                        try text.append(p.a, '\\');
                    } else if (!inside) {
                        try Flush.run(p, &out, &text, quoted);
                        try out.append(p.a, .{ .quoted = true, .kind = .{ .text = p.text[p.i - 1 .. p.i] } });
                    } else if (x == '$' or
                        x == '`' or
                        x == '\\' or
                        (x == '"' and mode != .here) or
                        (x == '}' and mode == .brace))
                    {
                        try text.append(p.a, x);
                    } else try text.appendSlice(p.a, &.{ '\\', x });
                },
                '\'' => {
                    p.i += 1;
                    if (inside) {
                        try text.append(p.a, c);
                        continue;
                    }
                    const end = mem.findScalarPos(u8, p.text, p.i, '\'') orelse return p.bad();
                    try Flush.run(p, &out, &text, quoted);
                    try out.append(p.a, .{ .quoted = true, .kind = .{ .text = p.text[p.i..end] } });
                    p.line += mem.count(u8, p.text[p.i..end], "\n");
                    p.i = end + 1;
                },
                '"' => {
                    p.i += 1;
                    if (mode == .here) {
                        try text.append(p.a, c);
                        continue;
                    }
                    try Flush.run(p, &out, &text, quoted);
                    const inner = try p.parts(.quote, true);
                    p.i += 1;
                    // `""` is a word, though an empty one.
                    if (inner.len == 0) {
                        try out.append(p.a, .{ .quoted = true, .kind = .{ .text = "" } });
                    } else {
                        try out.appendSlice(p.a, inner);
                    }
                },
                '`' => {
                    try Flush.run(p, &out, &text, inside);
                    p.i += 1;
                    const line = p.line;
                    var inner: ArrayList(u8) = .empty;
                    while (true) : (p.i += 1) {
                        if (p.i == p.text.len) return p.bad();
                        var x = p.text[p.i];
                        if (x == '`') break;
                        if (x == '\n') p.line += 1;
                        if (x == '\\') {
                            const y = p.at(1);
                            if (y == '`' or y == '\\' or y == '$' or (y == '"' and inside and mode != .here)) {
                                p.i += 1;
                                x = y;
                            }
                        }
                        try inner.append(p.a, x);
                    }
                    p.i += 1;
                    try out.append(p.a, .{ .quoted = inside, .kind = .{ .command = try p.within(inner.items, line) } });
                },
                '$' => {
                    const got = try p.dollar(inside) orelse {
                        try text.append(p.a, '$');
                        p.i += 1;
                        continue;
                    };
                    try Flush.run(p, &out, &text, inside);
                    try out.append(p.a, .{ .quoted = inside or got == .text, .kind = got });
                },
                else => {
                    try text.append(p.a, c);
                    p.i += 1;
                },
            }
        }
        try Flush.run(p, &out, &text, mode == .quote or mode == .here or quoted);
        return out.items;
    }

    fn within(p: *Parser, text: S, line: usize) Error!List {
        var inner: Parser = .{ .a = p.a, .text = text, .line = line };
        errdefer p.why = inner.why;
        const got = try inner.list(false);
        if (inner.i != text.len) return inner.bad();
        return got;
    }

    fn dollar(p: *Parser, quoted: bool) Error!?@FieldType(Part, "kind") {
        const c = p.at(1);
        if (c == '(') {
            if (p.at(2) == '(') if (try p.math()) |m| return .{ .math = m };
            p.i += 2;
            const inner = try p.list(false);
            try p.newlines();
            if (p.at(0) != ')') return p.bad();
            p.i += 1;
            return .{ .command = inner };
        }
        if (c == '{') {
            p.i += 2;
            return .{ .param = try p.braces(quoted) };
        }
        if (isName(c)) {
            p.i += 1;
            return .{ .param = .{ .name = p.name() } };
        }
        if (ascii.isDigit(c) or c != 0 and mem.findScalar(u8, "@*#?-$!", c) != null) {
            p.i += 2;
            return .{ .param = .{ .name = p.text[p.i - 1 .. p.i] } };
        }
        if (!quoted and c == '\'') {
            p.i += 2;
            return .{ .text = try p.spelled() };
        }
        if (!quoted and c == '"') return p.refuse("`$\"`");
        return null;
    }

    /// The rest of `$'a\nb'`.
    fn spelled(p: *Parser) Error!S {
        var out: ArrayList(u8) = .empty;
        while (true) {
            if (p.i == p.text.len) return p.bad();
            const c = p.text[p.i];
            p.i += 1;
            if (c == '\'') return out.items;
            if (c == '\n') p.line += 1;
            if (c != '\\' or p.i == p.text.len) {
                try out.append(p.a, c);
                continue;
            }
            const x = p.text[p.i];
            p.i += 1;
            if (regex.control(x)) |real| try out.append(p.a, real) else switch (x) {
                '0'...'7' => {
                    var n: u32 = x - '0';
                    for (0..2) |_| {
                        const y = p.at(0);
                        if (y < '0' or y > '7') break;
                        n = n * 8 + y - '0';
                        p.i += 1;
                    }
                    if (n == 0) return p.refuse("a byte 0 in `$'`");
                    try out.append(p.a, @truncate(n));
                },
                'b' => try out.append(p.a, 8),
                'e', 'E' => try out.append(p.a, 27),
                '\\', '\'', '"', '?' => try out.append(p.a, x),
                'x', 'u', 'U', 'c' => return p.refuse("a character by its number in `$'`"),
                else => {
                    if (x == '\n') p.line += 1;
                    try out.appendSlice(p.a, &.{ '\\', x });
                },
            }
        }
    }

    /// `$((`, or null when it is a subshell in a substitution.
    fn math(p: *Parser) Error!?Word {
        var i = p.i + 3;
        var deep: usize = 0;
        while (i < p.text.len) : (i += 1) switch (p.text[i]) {
            '(' => deep += 1,
            ')' => if (deep != 0) {
                deep -= 1;
            } else break,
            else => {},
        };
        if (i + 1 >= p.text.len or p.text[i + 1] != ')') return null;
        var inner: Parser = .{ .a = p.a, .text = p.text[p.i + 3 .. i], .line = p.line };
        errdefer p.why = inner.why;
        const got = try inner.parts(.here, true);
        p.line = inner.line;
        p.i = i + 2;
        return got;
    }

    fn braces(p: *Parser, quoted: bool) Error!Param {
        var out: Param = .{ .name = "" };
        if (p.at(0) == '#' and p.at(1) != '}' and (isName(p.at(1)) or ascii.isDigit(p.at(1)) or p.at(2) == '}')) {
            p.i += 1;
            out.op = .length;
        }
        if (p.at(0) == '!' and (isName(p.at(1)) or ascii.isDigit(p.at(1)))) {
            p.i += 1;
            out.named = true;
        }
        const start = p.i;
        if (isName(p.at(0))) out.name = p.name() else if (ascii.isDigit(p.at(0))) {
            while (ascii.isDigit(p.at(0))) p.i += 1;
            out.name = p.text[start..p.i];
        } else if (p.at(0) != 0 and mem.findScalar(u8, "@*#?-$!", p.at(0)) != null) {
            p.i += 1;
            out.name = p.text[start..p.i];
        } else return p.bad();
        if (p.at(0) == '[') {
            // The one array that every bash has.
            const end = mem.findScalarPos(u8, p.text, p.i, ']') orelse return p.bad();
            if (!tool.eql(out.name, "BASH_VERSINFO")) return p.refuse("an array");
            p.i = end + 1;
            out.name = p.text[start..p.i];
        }
        if (p.at(0) == '}') {
            p.i += 1;
            return out;
        }
        if (out.op == .length) return p.bad();
        if (p.at(0) == '/') {
            p.i += 1;
            out.op = switch (p.at(0)) {
                '/' => .swap_all,
                '#' => .swap_start,
                '%' => .swap_end,
                else => .swap,
            };
            if (out.op != .swap) p.i += 1;
            out.word = try p.parts(.cut, false);
            if (p.at(0) == '/') {
                p.i += 1;
                out.second = try p.parts(.brace, quoted);
            }
            p.i += 1;
            return out;
        }
        if (p.at(0) == ':') {
            out.colon = true;
            p.i += 1;
            if (mem.findScalar(u8, "-=?+", p.at(0)) == null) {
                out.op = .slice;
                out.colon = false;
                out.word = try p.parts(.slice, true);
                if (p.at(0) == ':') {
                    p.i += 1;
                    out.second = try p.parts(.slice, true);
                }
                if (p.at(0) != '}') return p.bad();
                p.i += 1;
                return out;
            }
        }
        const op = p.at(0);
        const twice = p.at(1) == op;
        out.op = switch (op) {
            '-' => .otherwise,
            '=' => .assign,
            '?' => .demand,
            '+' => .instead,
            '#' => if (twice) .heads else .head,
            '%' => if (twice) .tails else .tail,
            else => return p.refuse("a substitution that only bash has"),
        };
        p.i += 1;
        const cuts = op == '#' or op == '%';
        if (cuts and out.colon) return p.refuse("a substitution that only bash has");
        if (cuts and twice) p.i += 1;
        // The quotes around it do not make the pattern of a cut plain text.
        out.word = try p.parts(.brace, quoted and !cuts);
        p.i += 1;
        return out;
    }
};

pub fn isName(c: u8) bool {
    return ascii.isAlphabetic(c) or c == '_';
}
