//! m4 with the builtins and the reading rules of GNU m4 1.4, which macOS has and which assembly sources and autoconf's
//! output are written for. Commands of the shell, traces and frozen files are refused by name.
const std = @import("std");
const tool = @import("tool.zig");
const printf = @import("printf.zig");
const regex = @import("regex.zig");
const S = tool.S;
const eql = tool.eql;
const Error = tool.Error;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const fmt = std.fmt;
const mem = std.mem;

const Builtin = enum {
    __file__,
    __line__,
    __gnu__,
    __unix__,
    builtin,
    changecom,
    changequote,
    decr,
    define,
    defn,
    divert,
    divnum,
    dnl,
    dumpdef,
    errprint,
    esyscmd,
    eval,
    format,
    ifdef,
    ifelse,
    include,
    incr,
    index,
    indir,
    len,
    m4exit,
    m4wrap,
    maketemp,
    mkstemp,
    patsubst,
    popdef,
    pushdef,
    regexp,
    shift,
    sinclude,
    substr,
    syscmd,
    traceoff,
    traceon,
    translit,
    undefine,
    undivert,

    /// A name that stands for itself unless a parenthesis follows.
    fn shy(b: Builtin) bool {
        return switch (b) {
            .builtin,
            .decr,
            .define,
            .defn,
            .esyscmd,
            .eval,
            .format,
            .ifdef,
            .ifelse,
            .include,
            .incr,
            .index,
            .indir,
            .len,
            .m4wrap,
            .maketemp,
            .mkstemp,
            .patsubst,
            .popdef,
            .pushdef,
            .regexp,
            .sinclude,
            .substr,
            .syscmd,
            .translit,
            .undefine,
            => true,
            else => false,
        };
    }
};

/// What a macro stands for. An argument is one too, for `define(x, defn(`len'))`.
const Value = union(enum) {
    text: S,
    own: Builtin,

    fn bytes(v: Value) S {
        return if (v == .text) v.text else "";
    }
};

const Frame = struct { value: Value, at: usize = 0, file: ?S = null, line: usize = 1 };
const Buffer = ArrayList(u8);

/// The most that one input may expand to, so that a macro that calls itself without end is refused and not killed.
const most_steps = 50_000_000;
const deepest = 2000;

const M4 = struct {
    t: *tool.Tool,
    a: tool.A,
    macros: std.StringHashMapUnmanaged(ArrayList(Value)) = .empty,
    input: ArrayList(Frame) = .empty,
    open: S = "`",
    close: S = "'",
    comment: S = "#",
    comment_end: S = "\n",
    diversion: i64 = 0,
    diverted: std.array_hash_map.Auto(i64, Buffer) = .empty,
    wrapped: ArrayList(S) = .empty,
    dirs: ArrayList(S) = .empty,
    file: S = "NONE",
    line: usize = 0,
    status: u8 = 0,
    exit: bool = false,
    steps: usize = 0,
    depth: usize = 0,

    // -- input

    fn push(m: *M4, value: Value) Error!void {
        if (value == .text and value.text.len == 0) return;
        try m.input.append(m.a, .{ .value = value });
    }

    /// Drops what is read to its end.
    fn settle(m: *M4) ?*Frame {
        while (m.input.items.len != 0) {
            const f = &m.input.items[m.input.items.len - 1];
            if (f.file) |name| {
                m.file = name;
                m.line = f.line;
            }
            if (f.value == .own or f.at < f.value.text.len) return f;
            _ = m.input.pop();
        }
        return null;
    }

    fn peek(m: *M4) ?u8 {
        const f = m.settle() orelse return null;
        return if (f.value == .text) f.value.text[f.at] else null;
    }

    fn skip(m: *M4) void {
        const f = &m.input.items[m.input.items.len - 1];
        if (f.value.text[f.at] == '\n') f.line += 1;
        f.at += 1;
    }

    /// Takes `word` when it is next. It may go over from one expansion to the text after it.
    fn take(m: *M4, word: S) bool {
        if (word.len == 0 or m.peek() != word[0]) return false;
        var i = m.input.items.len;
        var left = word;
        while (left.len != 0) {
            if (i == 0) return false;
            i -= 1;
            const f = m.input.items[i];
            if (f.value == .own) return false;
            const rest = f.value.text[f.at..];
            const n = @min(rest.len, left.len);
            if (!eql(rest[0..n], left[0..n])) return false;
            left = left[n..];
        }
        for (word) |_| {
            _ = m.peek();
            m.skip();
        }
        return true;
    }

    // -- output

    fn put(m: *M4, to: ?*Buffer, bytes: S) Error!void {
        if (to) |buffer| return buffer.appendSlice(m.a, bytes);
        if (m.diversion < 0) return;
        if (m.diversion == 0) return m.t.out.add(m.a, bytes);
        const slot = try m.diverted.getOrPut(m.a, m.diversion);
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        try slot.value_ptr.appendSlice(m.a, bytes);
    }

    fn fault(m: *M4, comptime text: S, args: anytype) void {
        m.t.say("{s}: {d}: " ++ text, .{ m.file, m.line } ++ args);
    }

    fn fatal(m: *M4, comptime text: S, args: anytype) void {
        m.fault(text, args);
        m.status = 1;
        m.exit = true;
    }

    // -- reading

    /// Reads up to the end of the input. In an argument it ends at a comma or at the closing parenthesis, which it
    /// returns.
    fn read(m: *M4, to: ?*Buffer, whole: ?*?Builtin) Error!u8 {
        var deep: usize = 0;
        while (!m.exit) {
            m.steps += 1;
            if (m.steps > most_steps) return m.t.unsupported("an expansion without end", .{});
            const f = m.settle() orelse {
                if (whole != null) m.fatal("end of file in argument list", .{});
                return 0;
            };
            if (f.value == .own) {
                const own = f.value.own;
                _ = m.input.pop();
                if (whole) |w| {
                    if (to.?.items.len == 0) {
                        w.* = own;
                    }
                }
                continue;
            }
            const start = f.value.text[f.at];
            if (ascii.isAlphabetic(start) or start == '_') {
                var word: Buffer = .empty;
                while (m.peek()) |b| {
                    if (!ascii.isAlphanumeric(b) and b != '_') break;
                    try word.append(m.a, b);
                    m.skip();
                }
                const list = m.macros.getPtr(word.items);
                if (list) |values| {
                    if (try m.call(word.items, values.items[values.items.len - 1])) continue;
                }
                try m.put(to, word.items);
            } else if (m.take(m.comment)) {
                try m.put(to, m.comment);
                while (!m.take(m.comment_end)) {
                    const b = m.peek() orelse {
                        // A comment may end with its file.
                        if (m.input.items.len != 0) return m.t.unsupported("a builtin in a comment", .{});
                        break;
                    };
                    try m.put(to, &.{b});
                    m.skip();
                } else try m.put(to, m.comment_end);
            } else if (m.open.len != 0 and m.take(m.open)) {
                var level: usize = 1;
                var text: Buffer = .empty;
                while (true) {
                    // First the end, so that both quotes may be the same.
                    if (m.take(m.close)) {
                        level -= 1;
                        if (level == 0) break;
                        try text.appendSlice(m.a, m.close);
                    } else if (m.take(m.open)) {
                        level += 1;
                        try text.appendSlice(m.a, m.open);
                    } else if (m.peek()) |b| {
                        try text.append(m.a, b);
                        m.skip();
                    } else {
                        m.fatal("end of file in string", .{});
                        return 0;
                    }
                }
                try m.put(to, text.items);
            } else {
                if (whole != null) switch (start) {
                    '(' => deep += 1,
                    ')', ',' => if (deep == 0) {
                        m.skip();
                        return start;
                    } else if (start == ')') {
                        deep -= 1;
                    },
                    else => {},
                };
                m.skip();
                try m.put(to, &.{start});
            }
        }
        return 0;
    }

    /// False when the name stands for itself here.
    fn call(m: *M4, name: S, value: Value) Error!bool {
        const has = m.peek() == '(';
        if (value == .own and value.own.shy() and !has) return false;
        const file = m.file;
        const line = m.line;
        var args: ArrayList(Value) = .empty;
        try args.append(m.a, .{ .text = name });
        if (has) {
            m.skip();
            m.depth += 1;
            defer m.depth -= 1;
            if (m.depth > deepest) return m.t.unsupported("so deep a nest of calls", .{});
            while (true) {
                while (m.peek()) |b| if (ascii.isWhitespace(b)) m.skip() else break;
                var text: Buffer = .empty;
                var own: ?Builtin = null;
                const end = try m.read(&text, &own);
                if (m.exit) return true;
                try args.append(
                    m.a,
                    if (own != null and text.items.len == 0) .{ .own = own.? } else .{ .text = text.items },
                );
                if (end == ')') break;
            }
        }
        // A message names the line where the call began.
        const after = .{ m.file, m.line };
        m.file = file;
        m.line = line;
        defer m.file, m.line = after;
        switch (value) {
            .own => |b| try m.builtin(b, args.items),
            .text => |body| try m.push(.{ .text = try m.filled(body, args.items) }),
        }
        return true;
    }

    fn filled(m: *M4, body: S, args: []const Value) Error!S {
        if (mem.findScalar(u8, body, '$') == null) return body;
        var out: Buffer = .empty;
        var i: usize = 0;
        while (i < body.len) {
            if (body[i] != '$' or i + 1 == body.len) {
                try out.append(m.a, body[i]);
                i += 1;
                continue;
            }
            const x = body[i + 1];
            i += 2;
            switch (x) {
                '0'...'9' => {
                    var n: usize = x - '0';
                    while (i < body.len and ascii.isDigit(body[i])) : (i += 1) {
                        n = @min(n * 10 + body[i] - '0', args.len);
                    }
                    if (n < args.len) try out.appendSlice(m.a, args[n].bytes());
                },
                '#' => try out.print(m.a, "{d}", .{args.len - 1}),
                '*', '@' => try m.listed(&out, args[1..], x == '@'),
                else => {
                    try out.append(m.a, '$');
                    i -= 1;
                },
            }
        }
        return out.items;
    }

    fn listed(m: *M4, out: *Buffer, args: []const Value, quoted: bool) Error!void {
        for (args, 0..) |arg, i| {
            if (i != 0) try out.append(m.a, ',');
            if (quoted) try out.appendSlice(m.a, m.open);
            try out.appendSlice(m.a, arg.bytes());
            if (quoted) try out.appendSlice(m.a, m.close);
        }
    }

    // -- builtins

    fn number(m: *M4, args: []const Value, i: usize, usual: i64) i64 {
        if (i >= args.len) return usual;
        const text = mem.trimStart(u8, args[i].bytes(), " \t\n\r");
        if (text.len == 0) {
            if (args[i].bytes().len == 0 and usual != 0) return usual;
            m.fault("empty string treated as 0 in builtin `{s}'", .{args[0].text});
            return 0;
        }
        return fmt.parseInt(i32, text, 10) catch blk: {
            m.fault("non-numeric argument to builtin `{s}'", .{args[0].text});
            var end: usize = @intFromBool(text[0] == '-' or text[0] == '+');
            while (end < text.len and ascii.isDigit(text[end])) end += 1;
            break :blk fmt.parseInt(i32, text[0..end], 10) catch 0;
        };
    }

    fn result(m: *M4, n: i64) Error!void {
        try m.push(.{ .text = try fmt.allocPrint(m.a, "{d}", .{n}) });
    }

    fn set(m: *M4, name: S, value: Value, more: bool) Error!void {
        const slot = try m.macros.getOrPut(m.a, name);
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        if (more or slot.value_ptr.items.len == 0) {
            try slot.value_ptr.append(m.a, value);
        } else {
            slot.value_ptr.items[slot.value_ptr.items.len - 1] = value;
        }
    }

    fn include(m: *M4, name: S, quiet: bool) Error!void {
        const text = found: {
            if (try m.contents(name)) |text| break :found text;
            if (name.len != 0 and name[0] != '/') {
                for (m.dirs.items) |dir| if (try m.contents(try tool.join(m.a, dir, name))) |text| break :found text;
            }
            if (quiet) return;
            m.fault("cannot open `{s}': {s}", .{ name, tool.reason() });
            m.status = 1;
            return;
        };
        try m.input.append(m.a, .{ .value = .{ .text = text }, .file = name });
    }

    fn contents(m: *M4, file: S) Error!?S {
        if (file.len == 0) return null;
        const fd = tool.open(m.a, file, .{}) orelse return null;
        defer _ = std.c.close(fd);
        return tool.slurp(m.a, fd) catch |err| if (err == error.OutOfMemory) error.OutOfMemory else null;
    }

    fn release(m: *M4, n: i64) Error!void {
        if (n == m.diversion) return;
        const kept = m.diverted.fetchOrderedRemove(n) orelse return;
        try m.put(null, kept.value.items);
    }

    fn releaseAll(m: *M4) Error!void {
        const list = try m.a.dupe(i64, m.diverted.keys());
        mem.sort(i64, list, {}, std.sort.asc(i64));
        for (list) |n| try m.release(n);
    }

    fn builtin(m: *M4, b: Builtin, args: []const Value) Error!void {
        const a = m.a;
        const one: S = if (args.len > 1) args[1].bytes() else "";
        const two: S = if (args.len > 2) args[2].bytes() else "";
        switch (b) {
            .__file__ => {
                const text = try mem.concat(a, u8, &.{ m.open, m.file, m.close });
                try m.push(.{ .text = text });
            },
            .__line__ => try m.result(@intCast(m.line)),
            .__gnu__, .__unix__ => {},
            .define, .pushdef => {
                if (args.len < 2) return;
                if (args[1] == .own) return m.fault("{s}: invalid macro name ignored", .{args[0].text});
                try m.set(one, if (args.len > 2) args[2] else .{ .text = "" }, b == .pushdef);
            },
            .undefine => for (args[1..]) |arg| {
                _ = m.macros.remove(arg.bytes());
            },
            .popdef => for (args[1..]) |arg| if (m.macros.getPtr(arg.bytes())) |list| {
                _ = list.pop();
                if (list.items.len == 0) _ = m.macros.remove(arg.bytes());
            },
            .defn => {
                // The first ends on top, so they are pushed from the last.
                var i = args.len;
                while (i > 1) {
                    i -= 1;
                    const list = m.macros.get(args[i].bytes()) orelse continue;
                    const value = list.items[list.items.len - 1];
                    if (value == .own and args.len > 2) return m.t.unsupported("defn of a builtin among others", .{});
                    try m.push(if (value == .own)
                        value
                    else
                        .{ .text = try mem.concat(a, u8, &.{ m.open, value.text, m.close }) });
                }
            },
            .ifdef => {
                if (args.len < 3) return m.fault("too few arguments to builtin `ifdef'", .{});
                if (m.macros.contains(one)) try m.push(args[2]) else if (args.len > 3) try m.push(args[3]);
            },
            .ifelse => {
                if (args.len == 2) return;
                if (args.len < 4) return m.fault("too few arguments to builtin `ifelse'", .{});
                var rest = args[1..];
                while (true) {
                    if (eql(rest[0].bytes(), rest[1].bytes())) return m.push(rest[2]);
                    rest = rest[3..];
                    if (rest.len == 0) return;
                    if (rest.len < 3) return m.push(rest[0]);
                }
            },
            .shift => {
                var out: Buffer = .empty;
                if (args.len > 2) try m.listed(&out, args[2..], true);
                try m.push(.{ .text = out.items });
            },
            .len => try m.result(@intCast(one.len)),
            .index => try m.result(if (mem.find(u8, one, two)) |i| @intCast(i) else -1),
            .substr => {
                const from = m.number(args, 2, 0);
                const count = if (args.len > 3) m.number(args, 3, 0) else @as(i64, @intCast(one.len));
                if (args.len < 3 or from < 0 or count <= 0 or from >= one.len) {
                    return if (args.len < 3) m.push(.{ .text = one });
                }
                const rest = one[@intCast(from)..];
                try m.push(.{ .text = rest[0..@intCast(@min(count, @as(i64, @intCast(rest.len))))] });
            },
            .incr, .decr => try m.result(m.number(args, 1, 0) +% @as(i64, if (b == .incr) 1 else -1)),
            .eval => try m.eval(args),
            .translit => {
                const from = try ranges(a, two);
                const to = try ranges(a, if (args.len > 3) args[3].bytes() else "");
                var map: [256]?u8 = undefined;
                for (&map, 0..) |*x, i| x.* = @intCast(i);
                var seen: [256]bool = @splat(false);
                for (from, 0..) |x, i| {
                    if (!seen[x]) {
                        seen[x] = true;
                        map[x] = if (i < to.len) to[i] else null;
                    }
                }
                var out: Buffer = .empty;
                for (one) |x| if (map[x]) |y| try out.append(a, y);
                try m.push(.{ .text = out.items });
            },
            .dnl => while (m.peek()) |x| {
                m.skip();
                if (x == '\n') break;
            },
            .changequote => {
                m.open = if (args.len < 2) "`" else one;
                m.close = if (args.len < 3 or two.len == 0) "'" else two;
            },
            .changecom => {
                m.comment = if (args.len < 2) "" else one;
                m.comment_end = if (args.len < 3 or two.len == 0) "\n" else two;
            },
            .divert => m.diversion = m.number(args, 1, 0),
            .divnum => try m.result(m.diversion),
            .undivert => {
                if (args.len < 2) return m.releaseAll();
                for (args[1..]) |arg| {
                    if (fmt.parseInt(i64, arg.bytes(), 10)) |n| {
                        try m.release(n);
                    } else |_| if (try m.contents(arg.bytes())) |text| try m.put(null, text) else {
                        m.fault("cannot undivert `{s}': {s}", .{ arg.bytes(), tool.reason() });
                        m.status = 1;
                    }
                }
            },
            .errprint => {
                var out: Buffer = .empty;
                for (args[1..], 0..) |arg, i| {
                    if (i != 0) try out.append(a, ' ');
                    try out.appendSlice(a, arg.bytes());
                }
                try m.t.out.flush();
                try tool.put(2, out.items);
            },
            .include, .sinclude => if (args.len > 1) try m.include(one, b == .sinclude),
            .m4exit => {
                m.status = @truncate(@as(u64, @bitCast(m.number(args, 1, 0))));
                m.exit = true;
            },
            .m4wrap => {
                var out: Buffer = .empty;
                for (args[1..], 0..) |arg, i| {
                    if (i != 0) try out.append(a, ' ');
                    try out.appendSlice(a, arg.bytes());
                }
                try m.wrapped.append(a, out.items);
            },
            .builtin => {
                const own = std.meta.stringToEnum(Builtin, one) orelse
                    return m.fault("undefined builtin `{s}'", .{one});
                try m.builtin(own, args[1..]);
            },
            .indir => {
                const list = m.macros.get(one) orelse return m.fault("undefined macro `{s}'", .{one});
                switch (list.items[list.items.len - 1]) {
                    .own => |own| try m.builtin(own, args[1..]),
                    .text => |body| try m.push(.{ .text = try m.filled(body, args[1..]) }),
                }
            },
            .format => {
                var list: ArrayList(printf.Arg) = .empty;
                for (args[@min(args.len, 2)..]) |arg| {
                    try list.append(a, .{ .text = arg.bytes(), .number = fmt.parseFloat(f64, arg.bytes()) catch 0 });
                }
                try m.push(.{ .text = try printf.format(a, one, list.items) });
            },
            .regexp, .patsubst => try m.matched(b == .patsubst, args, one, two),
            .dumpdef, .esyscmd, .maketemp, .mkstemp, .syscmd, .traceoff, .traceon => return m.t.unsupported(
                "the builtin {s}",
                .{@tagName(b)},
            ),
        }
    }

    /// `regexp(text, what, instead)` and `patsubst(text, what, instead)`.
    fn matched(m: *M4, all: bool, args: []const Value, text: S, what: S) Error!void {
        if (args.len < 3) return m.fault("too few arguments to builtin `{s}'", .{args[0].text});
        const re = try regex.compile(m.a, try m.extended(what), .{ .extended = true });
        const instead: ?S = if (args.len > 3) args[3].bytes() else if (all) "" else null;
        var caps: [32]?regex.Span = @splat(null);
        var out: Buffer = .empty;
        var at: usize = 0;
        while (at <= text.len) {
            caps = @splat(null);
            if (!try re.search(m.a, text, at, true, &caps)) {
                if (!all) return if (instead == null) m.result(-1);
                break;
            }
            const found = caps[0].?;
            if (!all and instead == null) return m.result(@intCast(found.from));
            if (all) try out.appendSlice(m.a, text[at..found.from]);
            const to = instead.?;
            var i: usize = 0;
            while (i < to.len) : (i += 1) {
                if (to[i] != '\\' or i + 1 == to.len) {
                    try out.append(m.a, to[i]);
                    continue;
                }
                i += 1;
                const group: ?usize = if (to[i] == '&') 0 else if (ascii.isDigit(to[i])) to[i] - '0' else null;
                if (group) |g| {
                    if (caps[g]) |s| try out.appendSlice(m.a, text[s.from..s.to]);
                } else try out.append(m.a, to[i]);
            }
            if (!all) return m.push(.{ .text = out.items });
            at = found.to;
            if (found.to == found.from) {
                if (at < text.len) try out.append(m.a, text[at]);
                at += 1;
            }
        }
        if (at < text.len) try out.appendSlice(m.a, text[at..]);
        try m.push(.{ .text = out.items });
    }

    /// The expressions of emacs in the words of POSIX: there `+` and `?` are operators and `\(`, `\)` and `\|` too.
    fn extended(m: *M4, what: S) Error!S {
        var out: Buffer = .empty;
        var i: usize = 0;
        while (i < what.len) : (i += 1) switch (what[i]) {
            '(', ')', '|', '{', '}' => |x| try out.appendSlice(m.a, &.{ '\\', x }),
            '[' => {
                var end = i + 1;
                if (end < what.len and what[end] == '^') end += 1;
                if (end < what.len and what[end] == ']') end += 1;
                while (end < what.len and what[end] != ']') : (end += 1) {
                    if (what[end] == '[' and end + 1 < what.len and what[end + 1] == ':') {
                        end = (mem.findPos(u8, what, end, ":]") orelse what.len - 1) + 1;
                    }
                }
                if (end >= what.len) return error.InvalidRegex;
                try out.appendSlice(m.a, what[i .. end + 1]);
                i = end;
            },
            '\\' => {
                i += 1;
                if (i == what.len) return error.InvalidRegex;
                switch (what[i]) {
                    '(', ')', '|' => |x| try out.append(m.a, x),
                    'w' => try out.appendSlice(m.a, "[[:alnum:]_]"),
                    'W' => try out.appendSlice(m.a, "[^[:alnum:]_]"),
                    'b', '<', '>' => |x| try out.appendSlice(m.a, &.{ '\\', x }),
                    'B', '`', '\'', '1'...'9' => |x| return m.t.unsupported("`\\{c}` in an expression", .{x}),
                    else => |x| try out.appendSlice(m.a, if (ascii.isAlphanumeric(x)) &.{x} else &.{ '\\', x }),
                }
            },
            else => |x| try out.append(m.a, x),
        };
        return out.items;
    }

    fn eval(m: *M4, args: []const Value) Error!void {
        const text = if (args.len > 1) args[1].bytes() else "";
        const radix = m.number(args, 2, 10);
        const width = m.number(args, 3, 1);
        if (radix < 1 or radix > 36) return m.fault("radix in builtin `eval' out of range (radix = {d})", .{radix});
        if (radix == 1) return m.t.unsupported("eval in radix 1", .{});
        if (width < 0 or width > 4096) return m.fault("negative width to builtin `eval'", .{});
        var sum: Sum = .{ .text = text };
        const n = if (mem.trim(u8, text, " \t\n").len == 0) 0 else sum.whole() catch |err| {
            switch (err) {
                error.Divide => m.fault("divide by zero in eval: {s}", .{text}),
                error.Modulo => m.fault("modulo by zero in eval: {s}", .{text}),
                error.Syntax => m.fault("bad expression in eval: {s}", .{text}),
            }
            return;
        };
        var digits: [40]u8 = undefined;
        const plain = digits[0..fmt.printInt(&digits, @abs(n), @intCast(radix), .lower, .{})];
        var out: Buffer = .empty;
        if (n < 0) try out.append(m.a, '-');
        if (plain.len < width) try out.appendNTimes(m.a, '0', @as(usize, @intCast(width)) - plain.len);
        try out.appendSlice(m.a, plain);
        try m.push(.{ .text = out.items });
    }
};

/// `a-e`, and `e-a` backwards.
fn ranges(a: tool.A, text: S) Error!S {
    if (mem.findScalar(u8, text, '-') == null) return text;
    var out: Buffer = .empty;
    var i: usize = 0;
    while (i < text.len) : (i += 1) {
        if (text[i] != '-' or i == 0 or i + 1 == text.len) {
            try out.append(a, text[i]);
            continue;
        }
        i += 1;
        const end = text[i];
        var x = text[i - 2];
        while (x != end) {
            if (x < end) x += 1 else x -= 1;
            try out.append(a, x);
        }
    }
    return out.items;
}

/// The arithmetic of `eval`: C's operators on 32 bits, and `**`. GNU's 1.4.6 of macOS reads `!0+1` as `!(0+1)` and
/// divides in what `&&` skips. Later ones do as their manual says, and so does this.
const Sum = struct {
    text: S,
    at: usize = 0,
    /// Above 0 in a side that `&&` or `||` leaves out. There a division by zero is no fault.
    dead: usize = 0,

    const Fault = error{ Divide, Modulo, Syntax };
    const levels = [_][]const S{
        &.{"||"},       &.{"&&"},            &.{"|"},                    &.{"^"},
        &.{"&"},        &.{ "==", "!=" },    &.{ "<=", ">=", "<", ">" }, &.{ "<<", ">>" },
        &.{ "+", "-" }, &.{ "*", "/", "%" }, &.{"**"},
    };

    fn whole(s: *Sum) Fault!i32 {
        const n = try s.level(0);
        s.blank();
        return if (s.at == s.text.len) n else error.Syntax;
    }

    fn blank(s: *Sum) void {
        while (s.at < s.text.len and ascii.isWhitespace(s.text[s.at])) s.at += 1;
    }

    fn is(s: *Sum, op: S) bool {
        const rest = s.text[s.at..];
        if (!mem.startsWith(u8, rest, op)) return false;
        const next: u8 = if (rest.len > op.len) rest[op.len] else 0;
        return switch (op[0]) {
            '|', '&', '*' => op.len == 2 or next != op[0],
            '<', '>' => op.len == 2 or (next != op[0] and next != '='),
            else => true,
        };
    }

    fn level(s: *Sum, n: usize) Fault!i32 {
        if (n == levels.len) return s.unary();
        var left = try s.level(n + 1);
        while (true) {
            s.blank();
            const op = for (levels[n]) |op| {
                if (s.is(op)) break op;
            } else return left;
            s.at += op.len;
            const skips = (n == 0 and left != 0) or (n == 1 and left == 0);
            s.dead += @intFromBool(skips);
            // `**` goes from the right.
            const right = try s.level(if (n == levels.len - 1) n else n + 1);
            s.dead -= @intFromBool(skips);
            left = switch (n) {
                0 => @intFromBool(left != 0 or right != 0),
                1 => @intFromBool(left != 0 and right != 0),
                2 => left | right,
                3 => left ^ right,
                4 => left & right,
                5 => @intFromBool((left == right) == (op[0] == '=')),
                6 => @intFromBool(if (eql(op, "<"))
                    left < right
                else if (eql(op, "<="))
                    left <= right
                else if (eql(op, ">"))
                    left > right
                else
                    left >= right),
                7 => blk: {
                    const by: u5 = @truncate(@as(u32, @bitCast(right)));
                    break :blk if (op[0] == '<') left << by else left >> by;
                },
                8 => if (op[0] == '+') left +% right else left -% right,
                9 => if (op[0] == '*')
                    left *% right
                else if (right == 0)
                    (if (s.dead != 0) 0 else if (op[0] == '/') return error.Divide else return error.Modulo)
                else if (right == -1)
                    (if (op[0] == '/') 0 -% left else 0)
                else if (op[0] == '/')
                    @divTrunc(left, right)
                else
                    @rem(left, right),
                10 => power(left, right) orelse if (s.dead != 0) 0 else return error.Divide,
                else => unreachable,
            };
        }
    }

    fn power(base: i32, times: i32) ?i32 {
        if (times < 0) return switch (base) {
            0 => null,
            1 => 1,
            -1 => if (@mod(times, 2) == 0) 1 else -1,
            else => 0,
        };
        var out: i32 = 1;
        var square = base;
        var left = times;
        while (left != 0) : (left >>= 1) {
            if (left & 1 != 0) out *%= square;
            square *%= square;
        }
        return out;
    }

    fn unary(s: *Sum) Fault!i32 {
        s.blank();
        if (s.at == s.text.len) return error.Syntax;
        const b = s.text[s.at];
        s.at += 1;
        switch (b) {
            '-' => return 0 -% try s.unary(),
            '+' => return s.unary(),
            '~' => return ~try s.unary(),
            '!' => return @intFromBool(try s.unary() == 0),
            '(' => {
                const n = try s.level(0);
                s.blank();
                if (s.at == s.text.len or s.text[s.at] != ')') return error.Syntax;
                s.at += 1;
                return n;
            },
            '0'...'9' => {
                const start = s.at - 1;
                while (s.at < s.text.len and ascii.isAlphanumeric(s.text[s.at])) s.at += 1;
                var word = s.text[start..s.at];
                var radix: u32 = 10;
                if (word.len > 1 and word[0] == '0') {
                    const kind = ascii.toLower(word[1]);
                    radix = if (kind == 'x') 16 else if (kind == 'b') 2 else 8;
                    word = word[if (radix == 8) 1 else 2..];
                    if (kind == 'r') {
                        const end = s.at;
                        if (end == s.text.len or s.text[end] != ':') return error.Syntax;
                        radix = fmt.parseInt(u32, word[1..], 10) catch return error.Syntax;
                        if (radix < 1 or radix > 36) return error.Syntax;
                        s.at += 1;
                        while (s.at < s.text.len and ascii.isAlphanumeric(s.text[s.at])) s.at += 1;
                        word = s.text[end + 1 .. s.at];
                    }
                }
                var n: u32 = 0;
                for (word) |x| {
                    const digit = fmt.charToDigit(x, 36) catch return error.Syntax;
                    if (digit >= radix) return error.Syntax;
                    n = n *% radix +% digit;
                }
                return @bitCast(n);
            },
            else => return error.Syntax,
        }
    }
};

pub fn run(t: *tool.Tool) Error!u8 {
    var m: M4 = .{ .t = t, .a = t.a };
    var files: ArrayList(S) = .empty;
    var defined: ArrayList(struct { S, ?S }) = .empty;
    var prefix: S = "";
    var rest: tool.Letters = .{ .args = t.args };
    // Options may stand after files.
    while (true) {
        while (rest.next()) |x| switch (x) {
            'D' => {
                const v = try rest.value();
                const end = mem.findScalar(u8, v, '=') orelse v.len;
                try defined.append(t.a, .{ v[0..end], if (end == v.len) "" else v[end + 1 ..] });
            },
            'U' => try defined.append(t.a, .{ try rest.value(), null }),
            'I' => try m.dirs.append(t.a, try rest.value()),
            'P' => prefix = "m4_",
            'Q', 'E' => {},
            else => return t.unsupported("the option -{c}", .{x}),
        };
        const left = rest.left();
        if (left.len == 0) break;
        try files.append(t.a, left[0]);
        rest = .{ .args = left[1..] };
    }
    for (std.enums.values(Builtin)) |b| {
        const name = @tagName(b);
        // The marks of the system and of GNU keep their names.
        try m.set(if (name[0] == '_') name else try mem.concat(t.a, u8, &.{ prefix, name }), .{ .own = b }, false);
    }
    for (defined.items) |d| {
        if (d[1]) |text| try m.set(d[0], .{ .text = text }, false) else {
            _ = m.macros.remove(d[0]);
        }
    }
    if (files.items.len == 0) try files.append(t.a, "-");
    for (files.items) |file| {
        const text = try t.read(file) orelse {
            m.status = 1;
            continue;
        };
        try m.input.append(t.a, .{ .value = .{ .text = text }, .file = if (eql(file, "-")) "stdin" else file });
        _ = try m.read(null, null);
        if (m.exit) break;
    }
    // The last goes first. What an ending adds is an ending of its own.
    while (!m.exit and m.wrapped.items.len != 0) {
        m.file = "NONE";
        m.line = 0;
        mem.reverse(S, m.wrapped.items);
        const all = try mem.concat(t.a, u8, m.wrapped.items);
        m.wrapped = .empty;
        try m.push(.{ .text = all });
        _ = try m.read(null, null);
    }
    if (!m.exit) {
        m.diversion = 0;
        try m.releaseAll();
    }
    return m.status;
}
