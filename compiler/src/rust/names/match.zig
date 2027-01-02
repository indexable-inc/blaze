//! Thompson machine for a single matcher arm. Literal transitions can coexist.
//! Parsing a nonterminal commits immediately, even if a later token would
//! disambiguate it. Only the winning event chain becomes a capture table.
const std = @import("std");
const tt = @import("tt.zig");
const ids = @import("../ids.zig");
const entry = @import("../syntax/entry.zig");
const tokens = @import("../syntax/tokens.zig");
const Tag = tokens.Tag;
const View = tt.View;
const Symbol = ids.Symbol;
const known = @import("../symbols.zig").known;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const mem = std.mem;
pub const Parser = *const fn (A, *const tokens.Tokens, entry.Entry, u32) A.Error!entry.Parsed;
pub const Fragment = enum {
    ident,
    tt,
    lifetime,
    expr,
    expr_2021,
    ty,
    pat,
    pat_param,
    stmt,
    block,
    path,
    meta,
    vis,
    literal,
    item,
};
const Capture = struct { start: u32, end: u32, kind: Fragment, tail: ?Tag = null };
pub const Value = union(enum) { fragment: Capture, count: u32 };

/// A named fragment and the repetitions around it, outermost first.
const Slot = struct { name: Symbol, path: []const u32 };

/// Instances of a repetition and of a fragment are numbered in matching order. All children of one parent
/// instance are neighbours, so a repetition needs only the first child of each parent.
pub const Captures = struct {
    slots: []const Slot,
    /// Per repetition: where its firsts begin. firsts[start + p] to firsts[start + p + 1] are the children of p.
    groups: []const u32,
    firsts: []const u32,
    /// Per slot: where its fragments begin, one for each instance of its innermost repetition.
    starts: []const u32,
    values: []const Capture,

    /// Arms have a few names, all within one or two cache lines.
    fn slot(self: *const Captures, name: Symbol) ?usize {
        for (self.slots, 0..) |s, i| if (s.name == name) return i;
        return null;
    }

    pub fn depth(self: *const Captures, name: Symbol) ?u32 {
        return @intCast(self.slots[self.slot(name) orelse return null].path.len);
    }

    pub fn get(self: *const Captures, name: Symbol, indices: []const u32) ?Value {
        const s = self.slot(name) orelse return null;
        var parent: u32 = 0;
        for (self.slots[s].path, 0..) |group, i| {
            const range = self.firsts[self.groups[group] + parent ..][0..2];
            const count = range[1] - range[0];
            if (i == indices.len) return .{ .count = count };
            if (indices[i] >= count) return null;
            parent = range[0] + indices[i];
        }
        return .{ .fragment = self.values[self.starts[s] + parent] };
    }
};

const none = std.math.maxInt(u32);
const Op = union(enum) {
    literal: u32,
    /// The `crate` of a `$crate`.
    dollar_crate: u32,
    capture: struct { slot: u32, kind: Fragment, at: u32 },
    branch: struct { left: u32, right: u32 },
    enter: u32,
    exit,
    accept,
};

// A metavariable cannot cross the end of its token tree.
pub fn terminalDollar(v: View, i: u32, end: u32) bool {
    if (i + 1 == end) return true;
    const next = v.tokens.tags[i + 1];
    return next == .r_paren or next == .r_brace or next == .r_bracket or next == .close_none;
}

const max_depth = 128;
const Compile = struct {
    /// Lives as long as the matcher. Everything else is scratch.
    keep: A,
    a: A,
    pat: View,
    code: ArrayList(Op) = .empty,
    slots: ArrayList(Slot) = .empty,
    /// The parent of each repetition. Zero is the whole arm.
    parents: ArrayList(u32) = .empty,
    groups: [max_depth]u32 = undefined,

    fn pc(self: *Compile) u32 {
        return @intCast(self.code.items.len);
    }

    fn emit(self: *Compile, op: Op) !void {
        if (self.code.items.len >= std.math.maxInt(u32)) return error.MatcherTooLarge;
        try self.code.append(self.a, op);
    }

    fn sequence(
        self: *Compile,
        first: u32,
        last: u32,
        level: usize,
    ) error{
        OutOfMemory,
        MatcherTooLarge,
        InvalidMatcher,
        EmptyRepetition,
        DuplicateBinding,
        UnknownFragment,
        MatcherTooDeep,
    }!bool {
        const tags = self.pat.tokens.tags;
        var nullable = true;
        var i = first;
        while (i < last) {
            // rustc has always read past a doc comment here, and crates rely on it.
            if (tags[i] == .doc_outer or tags[i] == .doc_inner) {
                i += 1;
                continue;
            }
            if (tags[i] != .dollar or terminalDollar(self.pat, i, last)) {
                try self.emit(.{ .literal = i });
                nullable = false;
                i += 1;
                continue;
            }
            i += 1;
            if (tags[i] == .kw_crate) {
                try self.emit(.{ .dollar_crate = i });
                nullable = false;
                i += 1;
                continue;
            }
            if (tt.ident(tags[i])) {
                if (last - i < 3 or tags[i + 1] != .colon) return error.InvalidMatcher;
                const name = try self.pat.symbols.intern(self.pat.word(i));
                const kind = std.meta.stringToEnum(Fragment, self.pat.word(i + 2)) orelse return error.UnknownFragment;
                for (self.slots.items) |s| if (s.name == name) return error.DuplicateBinding;
                const slot: u32 = @intCast(self.slots.items.len);
                try self.slots.append(self.a, .{
                    .name = name,
                    .path = try self.keep.dupe(u32, self.groups[0..level]),
                });
                try self.emit(.{ .capture = .{ .slot = slot, .kind = kind, .at = i } });
                i += 3;
                if (kind != .vis) nullable = false;
                continue;
            }
            if (tags[i] != .l_paren) return error.InvalidMatcher;
            if (level == max_depth) return error.MatcherTooDeep;
            const close = self.pat.mate(i);
            if (close <= i or close >= last - 1) return error.InvalidMatcher;
            var op = close + 1;
            const sep = tags[op] != .plus and tags[op] != .star and tags[op] != .question;
            if (sep) op += 1;
            if (op >= last) return error.InvalidMatcher;
            const kleene = tags[op];
            if (kleene != .plus and kleene != .star and (kleene != .question or sep)) return error.InvalidMatcher;
            const skip = self.pc();
            if (kleene != .plus) try self.emit(.accept);
            const enter = self.pc();
            const group: u32 = @intCast(self.parents.items.len);
            try self.parents.append(self.a, if (level == 0) 0 else self.groups[level - 1]);
            self.groups[level] = group;
            try self.emit(.{ .enter = group });
            const empty = try self.sequence(i + 1, close, level + 1);
            if (empty and !sep and kleene != .question) return error.EmptyRepetition;
            if (!empty and kleene == .plus) nullable = false;
            try self.emit(.exit);
            if (kleene != .question) {
                const repeat = self.pc();
                try self.emit(.accept);
                if (sep) {
                    try self.emit(.{ .literal = close + 1 });
                    try self.emit(.{ .branch = .{ .left = enter, .right = enter } });
                }
                self.code.items[repeat] = .{ .branch = .{
                    .left = if (sep) repeat + 1 else enter,
                    .right = self.pc(),
                } };
            }
            if (kleene != .plus) self.code.items[skip] = .{ .branch = .{ .left = enter, .right = self.pc() } };
            i = op + 1;
        }
        return nullable;
    }
};

const Event = struct { pc: u32, prev: u32, start: u32, end: u32, tail: ?Tag = null };
const State = struct { pc: u32, history: u32 };
const States = ArrayList(State);

fn record(a: A, events: *ArrayList(Event), state: State, start: u32, end: u32, tail: ?Tag) !State {
    if (events.items.len >= std.math.maxInt(u32)) return error.MatcherTooLarge;
    try events.append(a, .{ .pc = state.pc, .prev = state.history, .start = start, .end = end, .tail = tail });
    return .{ .pc = state.pc + 1, .history = @intCast(events.items.len) };
}

pub fn run(a: A, pattern: View, start: u32, end: u32, input: View, first: u32, last: u32, parse: ?Parser) !?Captures {
    const matcher = try compile(a, a, pattern, start, end);
    return matcher.match(a, input, first, last, parse);
}

pub fn compile(keep: A, a: A, pattern: View, start: u32, end: u32) !Matcher {
    if (start > end or end >= pattern.tokens.tags.len) return error.InvalidMatcher;
    var c: Compile = .{ .keep = keep, .a = a, .pat = pattern };
    try c.parents.append(a, none);
    _ = try c.sequence(start, end, 0);
    try c.emit(.accept);
    try checkFollowers(a, c.code.items, pattern);
    return .{
        .definition = pattern,
        .instructions = try keep.dupe(Op, c.code.items),
        .slots = try keep.dupe(Slot, c.slots.items),
        .parents = try keep.dupe(u32, c.parents.items),
    };
}

// rustc checks the token after a repetition and any explicit separator,
// but does not enforce FIRST/FOLLOW disjointness on a bare loop back.
// Each edge is traversed at most once per distinct restriction.
const Follow = enum(u3) {
    expr,
    pat,
    pat_param,
    ty,
    vis,

    fn allows(self: Follow, op: Op, view: View) bool {
        switch (op) {
            .literal, .dollar_crate => |at| {
                const tag = view.tokens.tags[at];
                switch (tag) {
                    .r_paren, .r_bracket, .r_brace, .comma => return true,
                    else => {},
                }
                return switch (self) {
                    .expr => tag == .semi or tag == .fat_arrow,
                    .pat, .pat_param => tag == .fat_arrow or
                        tag == .eq or
                        tag == .kw_if or
                        tag == .kw_in or
                        (self == .pat_param and tag == .pipe),
                    .ty => switch (tag) {
                        .fat_arrow,
                        .eq,
                        .pipe,
                        .semi,
                        .colon,
                        .gt,
                        .shr,
                        .l_bracket,
                        .l_brace,
                        .kw_as,
                        .kw_where,
                        => true,
                        else => false,
                    },
                    // Any word but `priv` may follow, `struct` too.
                    .vis => (tt.ident(tag) or canStart(.ty, tag, view, at, view.tokens.editionAt(at))) and
                        !(tag == .ident and mem.eql(u8, view.word(at), "priv")),
                };
            },
            .capture => |c| return switch (self) {
                .ty => c.kind == .block,
                .vis => c.kind == .ident or c.kind == .ty or c.kind == .path,
                .expr, .pat, .pat_param => false,
            },
            .accept => return true,
            .enter, .exit, .branch => unreachable,
        }
    }
};

fn checkFollowers(a: A, code: []const Op, view: View) !void {
    var work: ArrayList(u32) = .empty;
    defer work.deinit(a);
    const seen = try a.alloc(u8, code.len);
    defer a.free(seen);
    @memset(seen, 0);
    for (code, 0..) |op, i| {
        if (op != .capture) continue;
        const follow: Follow = switch (op.capture.kind) {
            .expr, .expr_2021, .stmt => .expr,
            .pat => if (@backingInt(view.tokens.editionAt(op.capture.at)) < @backingInt(ids.Edition.rust2021))
                .pat_param
            else
                .pat,
            .pat_param => .pat_param,
            .ty, .path => .ty,
            .vis => .vis,
            .ident, .tt, .lifetime, .item, .block, .literal, .meta => continue,
        };
        const bit = @as(u8, 1) << @backingInt(follow);
        try work.append(a, @intCast(i + 1));
        while (work.pop()) |pc| {
            if (seen[pc] & bit != 0) continue;
            seen[pc] |= bit;
            switch (code[pc]) {
                .enter, .exit => try work.append(a, pc + 1),
                .branch => |b| {
                    if (b.left > pc) try work.append(a, b.left);
                    if (b.left != b.right and b.right > pc) try work.append(a, b.right);
                },
                .accept, .literal, .dollar_crate, .capture => if (!follow.allows(code[pc], view))
                    return error.InvalidFragmentFollower,
            }
        }
    }
}

pub const Matcher = struct {
    definition: View,
    instructions: []const Op,
    slots: []const Slot,
    parents: []const u32,

    pub fn match(self: Matcher, a: A, input: View, first: u32, last: u32, parse: ?Parser) !?Captures {
        var whole: Input = .{ .view = input, .first = first, .last = last };
        return self.matchIn(a, &whole, parse);
    }

    /// Everything allocated, the captures too, is scratch of this one call. All arms of one macro
    /// call share `whole` and its memory.
    pub fn matchIn(self: Matcher, a: A, whole: *Input, parse: ?Parser) !?Captures {
        const input = whole.view;
        const first = whole.first;
        const last = whole.last;
        if (first > last or last >= input.tokens.tags.len) return error.InvalidMatcher;
        const pattern = self.definition;
        const code = self.instructions;
        var events: ArrayList(Event) = .empty;
        var ready: States = .empty;
        var next: States = .empty;
        try ready.append(a, .{ .pc = 0, .history = 0 });
        // Two visits suffice to prove ambiguity. Keep both until they fail or accept.
        const visited = try a.alloc(u8, code.len);
        @memset(visited, 0);
        var at = first;
        var rest: ?Tag = null;
        while (ready.items.len != 0) {
            var fragment: ?State = null;
            var done: ?State = null;
            var i: usize = 0;
            while (i < ready.items.len) : (i += 1) {
                const state = ready.items[i];
                const pc = state.pc;
                if (visited[pc] == 2) continue;
                visited[pc] += 1;
                switch (code[pc]) {
                    .enter, .exit => try ready.append(a, try record(a, &events, state, at, at, null)),
                    .branch => |b| {
                        try ready.append(a, .{ .pc = b.left, .history = state.history });
                        if (b.left != b.right) try ready.append(a, .{ .pc = b.right, .history = state.history });
                    },
                    .literal => |tok| {
                        if (at < last and
                            pattern.tokens.tags[tok] == (rest orelse input.tokens.tags[at]) and
                            (rest != null or pattern.tokens.text.at(tok) == input.tokens.text.at(at)) and
                            (pattern.tokens.tags[tok] != .kw_crate or
                                pattern.origin(tok).dollar == input.origin(at).dollar))
                        {
                            try next.append(a, .{ .pc = pc + 1, .history = state.history });
                        }
                    },
                    .dollar_crate => if (at < last and
                        rest == null and
                        input.tokens.tags[at] == .kw_crate and
                        input.origin(at).dollar)
                    {
                        try next.append(a, .{ .pc = pc + 1, .history = state.history });
                    },
                    .capture => |cap| {
                        const tag = rest orelse if (at < last) input.tokens.tags[at] else Tag.eof;
                        if (canStart(cap.kind, tag, input, at, pattern.tokens.editionAt(cap.at))) {
                            if (fragment != null) return error.Ambiguous;
                            fragment = state;
                        }
                    },
                    .accept => if (at == last) {
                        if (done != null) return error.Ambiguous;
                        done = state;
                    },
                }
            }
            for (ready.items) |s| visited[s.pc] = 0;
            // At EOF a completed arm wins over starting another repetition
            // with an empty visibility. Two complete parses still conflict.
            if (at == last and done != null) fragment = null;
            if (fragment) |state| {
                if (next.items.len != 0 or done != null) return error.Ambiguous;
                const cap = code[state.pc].capture;
                if (rest) |suffix| {
                    std.debug.assert(at < last);
                    if (cap.kind != .tt) return error.SplitFragmentStart;
                    try next.append(a, try record(a, &events, state, at, at, suffix));
                    at += 1;
                    rest = null;
                } else {
                    const edition = pattern.tokens.editionAt(cap.at);
                    const bound = try consume(whole, a, cap.kind, edition, at, parse) orelse return null;
                    const tail = if (bound.split) |split| split.taken else null;
                    try next.append(a, try record(a, &events, state, at, bound.end, tail));
                    at = bound.end;
                    if (bound.split) |split| rest = split.left;
                }
            } else if (done) |state| {
                return try self.replay(a, events.items, state.history);
            } else if (at == last) return null else {
                at += 1;
                rest = null;
            }
            ready.clearRetainingCapacity();
            mem.swap(States, &ready, &next);
        }
        return null;
    }

    fn replay(self: Matcher, a: A, events: []Event, end: u32) !Captures {
        const code = self.instructions;
        const counts = try a.alloc(u32, self.parents.len);
        @memset(counts, 0);
        counts[0] = 1;
        // Turn the winning chain around, and count the instances of each repetition.
        var i = end;
        var next: u32 = 0;
        while (i != 0) {
            const e = &events[i - 1];
            if (code[e.pc] == .enter) counts[code[e.pc].enter] += 1;
            const prev = e.prev;
            e.prev = next;
            next = i;
            i = prev;
        }
        const groups = try a.alloc(u32, counts.len);
        const starts = try a.alloc(u32, self.slots.len);
        var firsts_len: u32 = 0;
        for (groups[1..], self.parents[1..]) |*g, parent| {
            g.* = firsts_len;
            firsts_len += counts[parent] + 1;
        }
        var values_len: u32 = 0;
        for (starts, self.slots) |*start, s| {
            start.* = values_len;
            values_len += if (s.path.len == 0) 1 else counts[s.path[s.path.len - 1]];
        }
        const firsts = try a.alloc(u32, firsts_len);
        @memset(firsts, 0);
        // The winning chain passes every fragment of an instance once, so it writes every value.
        const values = try a.alloc(Capture, values_len);
        const seen = try a.alloc(u32, counts.len);
        @memset(seen, 0);
        var stack: [max_depth]u32 = undefined;
        var n: usize = 0;
        var parent: u32 = 0;
        while (next != 0) {
            const e = events[next - 1];
            switch (code[e.pc]) {
                .enter => |g| {
                    stack[n] = parent;
                    n += 1;
                    const at = seen[g];
                    seen[g] += 1;
                    firsts[groups[g] + parent + 1] = seen[g];
                    parent = at;
                },
                .exit => {
                    n -= 1;
                    parent = stack[n];
                },
                .capture => |c| if (c.slot != none) {
                    values[starts[c.slot] + parent] = .{
                        .start = e.start,
                        .end = e.end,
                        .kind = c.kind,
                        .tail = e.tail,
                    };
                },
                .literal, .dollar_crate, .branch, .accept => unreachable,
            }
            next = e.prev;
        }
        // A parent without children ends where the one before it ended.
        for (groups[1..], self.parents[1..]) |g, p| {
            const row = firsts[g..][0 .. counts[p] + 1];
            for (row[1..], row[0 .. row.len - 1]) |*x, before| x.* = @max(x.*, before);
        }
        return .{ .slots = self.slots, .groups = groups, .firsts = firsts, .starts = starts, .values = values };
    }
};

fn isLiteral(t: Tag) bool {
    return (@backingInt(t) >= @backingInt(Tag.int_lit) and @backingInt(t) <= @backingInt(Tag.raw_c_str_lit)) or
        t == .kw_true or
        t == .kw_false;
}

fn canStart(kind: Fragment, t: Tag, input: View, at: u32, edition: ids.Edition) bool {
    if (t == .eof) return kind == .vis;
    if (t == .open_none) return switch (kind) {
        .ty => switch (input.origin(at).wrap) {
            .ty, .path => true,
            else => false,
        },
        .tt, .expr, .expr_2021, .pat, .pat_param, .stmt, .item, .block, .path, .meta, .literal, .vis => true,
        else => false,
    };
    if (t == .close_none or t == .r_paren or t == .r_brace or t == .r_bracket) return false;
    const ident = tt.ident(t);
    const path = ident or t == .colon_colon;
    const type_prefix = switch (t) {
        .l_paren, .l_bracket, .bang, .star, .amp, .amp_amp, .lt, .shl, .question => true,
        else => false,
    };
    return switch (kind) {
        .tt => true,
        .ident => ident and !mem.eql(u8, input.word(at), "_"),
        .lifetime => t == .lifetime,
        .block => t == .l_brace,
        .path, .meta => path,
        .vis => t == .comma or path or type_prefix,
        .ty => type_prefix or t == .lifetime or (path and beginsType(&input.tokens, at)),
        .literal => t == .minus or isLiteral(t),
        .item, .stmt => true,
        .pat, .pat_param => path or
            type_prefix or
            t == .minus or
            isLiteral(t) or
            t == .dot_dot or
            t == .dot_dot_eq or
            (kind == .pat and @backingInt(edition) >= @backingInt(ids.Edition.rust2021) and t == .pipe),
        .expr, .expr_2021 => blk: {
            if ((kind == .expr_2021 or @backingInt(edition) < @backingInt(ids.Edition.rust2024)) and
                (t == .kw_const or (t == .ident and mem.eql(u8, input.word(at), "_")))) break :blk false;
            break :blk (path and beginsExpr(t, edition)) or
                (type_prefix and t != .question) or
                isLiteral(t) or
                switch (t) {
                    .l_brace, .minus, .pipe, .pipe_pipe, .lifetime, .dot_dot, .dot_dot_eq, .pound => true,
                    else => false,
                };
        },
    };
}

/// Whether a name or a keyword begins a type. One that does not ends the arm: `const` is no type
/// that fails to parse.
fn beginsType(input: *const tokens.Tokens, at: u32) bool {
    const t = input.classify(at);
    return switch (t) {
        .colon_colon,
        .kw_self,
        .kw_Self,
        .kw_super,
        .kw_crate,
        .kw_for,
        .kw_impl,
        .kw_fn,
        .kw_unsafe,
        .kw_extern,
        .kw_dyn,
        => true,
        .kw_try, .kw_gen => false,
        .ident => switch (input.text.at(at)) {
            known("_"), known("typeof") => true,
            else => |word| !tokens.reserved(word),
        },
        else => tokens.isIdentLike(t),
    };
}

fn beginsExpr(t: Tag, edition: ids.Edition) bool {
    return switch (t) {
        .colon_colon, .kw_self, .kw_Self, .kw_super, .kw_crate => true,
        .kw_async,
        .kw_break,
        .kw_const,
        .kw_continue,
        .kw_false,
        .kw_for,
        .kw_if,
        .kw_loop,
        .kw_match,
        .kw_move,
        .kw_return,
        .kw_static,
        .kw_true,
        .kw_unsafe,
        .kw_while,
        => true,
        .kw_await, .kw_dyn => edition == .rust2015,
        else => tokens.isIdentLike(t),
    };
}

// The matcher sees an opaque nonterminal. Syntax must see a literal to
// distinguish a const argument from a type. Project once per invocation,
// keeping capture positions in the original buffer.
pub fn literalGroup(v: View, i: u32) bool {
    return v.tokens.tags[i] == .open_none and v.mate(i) - i == 2 and isLiteral(v.tokens.tags[i + 1]);
}

/// The input of a macro call. Most arms fail before a fragment parser needs the projection, which
/// reads all of the input.
pub const Input = struct {
    view: View,
    first: u32,
    last: u32,
    caller: ?*const @import("crate.zig").Crate = null,
    projection: ?Projection = null,

    fn projected(self: *Input, a: A) !*Projection {
        if (self.projection == null) self.projection = try .init(a, self.view, self.first, self.last);
        return &self.projection.?;
    }

    // A forwarded expression's invisible parentheses come from the macro. The first
    // token inside comes from its writer, possibly a .bl file still on a Rust edition.
    fn callerExtensions(self: *const Input, input: *const tokens.Tokens, start: u32) bool {
        var first = start;
        while (first < input.tags.len and input.tags[first] == .open_none) first += 1;
        if (first == input.tags.len) return false;
        if (@import("../edition.zig").enabled(.macro_extensions, input.editionAt(first))) return true;
        const caller = self.caller orelse return false;
        var writer = caller;
        var file = self.view.buffer;
        if (input.origin != .file) {
            // An argument keeps its span, a template refers to its defining crate's buffers.
            const origin = input.origin.at(first);
            if (@import("builtin/scope.zig").definition(caller, origin.context)) |def| writer = caller.home(def);
            file = origin.span.buffer;
        }
        const i = @backingInt(file);
        if (i >= writer.sources().len) return false;
        const from = writer.sources()[i].from;
        return from == .file and mem.endsWith(u8, from.file, ".bl");
    }
};

const Projection = struct {
    tokens_: tokens.Tokens,
    first: u32 = 0,
    forward: []const u32 = &.{},
    back: []const u32 = &.{},

    fn wrapper(v: View, i: u32) bool {
        const tag = v.tokens.tags[i];
        return (tag == .open_none or tag == .close_none) and !v.origin(i).wrap.groups();
    }

    fn init(a: A, v: View, first: u32, last: u32) !Projection {
        const raw: Projection = .{ .tokens_ = v.tokens };
        if (v.tokens.origin == .file) return raw;
        var i = first;
        while (i < last) : (i += 1) if (literalGroup(v, i) or wrapper(v, i)) break;
        if (i == last) return raw;
        const len = last - first + 1;
        const forward = try a.alloc(u32, len);
        const back = try a.alloc(u32, len);
        const tags = try a.alloc(Tag, len);
        const text = try a.alloc(Symbol, len);
        const origins = try a.alloc(tokens.Tokens.Origin, len);
        i = first;
        var n: u32 = 0;
        // The parser sees a complete item even if its visibility, attributes
        // and body arrived as separate opaque captures. End offsets include
        // trailing closing wrappers but never the next fragment's opener.
        back[0] = first;
        var opaque_start = false;
        while (i < last) {
            if (wrapper(v, i)) {
                forward[i - first] = n;
                if (v.tokens.tags[i] == .open_none and v.mate(i) > i + 1 and v.origin(i).wrap != .path)
                    opaque_start = true;
                if (v.tokens.tags[i] == .close_none and v.mate(i) >= first and forward[v.mate(i) - first] < n) {
                    back[n] = i + 1;
                }
                i += 1;
                continue;
            }
            const group = literalGroup(v, i);
            const pos = i + @as(u32, @intFromBool(group));
            const end = if (group) i + 3 else i + 1;
            if (end > last) return error.InvalidFragment;
            @memset(forward[i - first .. end - first], n);
            tags[n] = v.tokens.tags[pos];
            text[n] = v.tokens.text.at(pos);
            origins[n] = v.origin(pos);
            if (opaque_start) origins[n].wrap = .forward;
            opaque_start = false;
            n += 1;
            back[n] = end;
            i = end;
        }
        forward[last - first] = n;
        tags[n] = .eof;
        text[n] = .empty;
        origins[n] = v.origin(last);
        return .{
            .first = first,
            .forward = forward,
            .back = back[0 .. n + 1],
            .tokens_ = .{
                .symbols = v.symbols,
                .tags = tags[0 .. n + 1],
                .text = .{ .all = text[0 .. n + 1] },
                .origin = .{ .loose = origins[0 .. n + 1] },
                .edition = v.tokens.edition,
            },
        };
    }
};

const Boundary = struct { end: u32, split: ?entry.Split = null };

fn consume(whole: *Input, a: A, kind: Fragment, edition: ids.Edition, at: u32, parse: ?Parser) !?Boundary {
    const input = whole.view;
    const last = whole.last;
    if ((kind == .item or kind == .stmt) and Projection.wrapper(input, at))
        return consumePlain(whole, a, kind, edition, at, last, parse);
    if (input.tokens.tags[at] == .open_none) switch (kind) {
        .literal, .vis, .path, .meta, .block, .item, .stmt => {
            const close = input.mate(at);
            if (close >= last) return null;
            if (at + 1 == close) return if (kind == .vis) .{ .end = close + 1 } else null;
            if (!canStart(kind, input.tokens.tags[at + 1], input, at + 1, edition)) return null;
            const inner = try consumePlain(whole, a, kind, edition, at + 1, close, parse) orelse return null;
            return if (inner.end == close) .{ .end = close + 1 } else null;
        },
        else => {},
    };
    return consumePlain(whole, a, kind, edition, at, last, parse);
}

fn consumePlain(
    whole: *Input,
    a: A,
    kind: Fragment,
    edition: ids.Edition,
    at: u32,
    last: u32,
    parse: ?Parser,
) !?Boundary {
    const input = whole.view;
    const mode: entry.Entry = switch (kind) {
        .ident, .lifetime => return .{ .end = at + 1 },
        .tt => switch (input.tokens.tags[at]) {
            .l_paren, .l_brace, .l_bracket, .open_none => {
                const close = input.mate(at);
                return if (close > at and close < last) .{ .end = close + 1 } else null;
            },
            else => return .{ .end = at + 1 },
        },
        .vis => if (at == last or input.tokens.tags[at] != .kw_pub) return .{ .end = at } else .vis,
        .literal => {
            const pos = at + @as(u32, @intFromBool(input.tokens.tags[at] == .minus));
            return if (pos < last and isLiteral(input.tokens.tags[pos])) .{ .end = pos + 1 } else null;
        },
        .expr => if (@backingInt(edition) < @backingInt(ids.Edition.rust2024)) .expr_2021 else .expr,
        .pat => if (@backingInt(edition) < @backingInt(ids.Edition.rust2021)) .pat_no_top_alt else .pat,
        .pat_param => .pat_no_top_alt,
        inline else => |k| @field(entry.Entry, @tagName(k)),
    };
    const parseFragment = parse orelse return error.FragmentParserUnavailable;
    const projection = try whole.projected(a);
    const start = if (projection.forward.len == 0) at else projection.forward[at - projection.first];
    // An expression or an item is written whole by the caller. After a type the macro may go on with a `|` of its own.
    projection.tokens_.extensions = switch (kind) {
        .expr, .expr_2021, .stmt, .block, .item => whole.callerExtensions(&projection.tokens_, start),
        else => @import("../edition.zig").enabled(.macro_extensions, edition),
    };
    var parsed = try parseFragment(a, &projection.tokens_, mode, start);
    defer parsed.tree.deinit(a);
    if (parsed.tree.faults().len != 0 or parsed.end <= start) return error.InvalidFragment;
    const end = if (projection.back.len == 0)
        parsed.end
    else if (parsed.end < projection.back.len)
        projection.back[parsed.end]
    else
        return error.InvalidFragment;
    if (parsed.split != null and end >= last) return error.InvalidFragment;
    if (end > last) {
        if (projection.forward.len != 0 and projection.forward[last - projection.first] == parsed.end) {
            return .{ .end = last };
        }
        return error.InvalidFragment;
    }
    return .{ .end = end, .split = parsed.split };
}

test "rust.names a matcher holds crate and the arrow <- as tokens" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    for ([_][3][]const u8{
        .{ "@parse crate::$x:ident", "@parse crate::Ix0", "@parse self::Ix0" },
        .{ "m $t:tt", "m <-", "m < -" },
        .{ "<- $t:tt", "<- 1", "< 1" },
    }) |row| {
        const pattern = try tt.lex(a, symbols, row[0], .rust2021);
        for (row[1..], 0..) |src, i| {
            const input = try tt.lex(a, symbols, src, .rust2021);
            const caps = try run(
                a,
                pattern,
                0,
                @intCast(pattern.tokens.tags.len - 1),
                input,
                0,
                @intCast(input.tokens.tags.len - 1),
                null,
            );
            try t.expectEqual(i == 0, caps != null);
        }
    }
    // Only a `$crate` that another macro wrote matches one, as in rustc.
    const pattern = try tt.lex(a, symbols, "$crate", .rust2021);
    const input = try tt.lex(a, symbols, "crate", .rust2021);
    try t.expectEqual(
        null,
        try run(
            a,
            pattern,
            0,
            @intCast(pattern.tokens.tags.len - 1),
            input,
            0,
            @intCast(input.tokens.tags.len - 1),
            null,
        ),
    );
}

test "rust.names NFA empty nested captures, separator forks and local ambiguity" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const pattern = try tt.lex(a, symbols, "$($i:ident [$($x:tt),*]),+ $(,)?", .rust2021);
    const end: u32 = @intCast(pattern.tokens.tags.len - 1);
    const name: Symbol = try symbols.intern("x");
    for ([_][]const u8{ "a[], b[1,(z)]", "a[], b[1,(z)]," }) |src| {
        const input = try tt.lex(a, symbols, src, .rust2021);
        const caps = (try run(a, pattern, 0, end, input, 0, @intCast(input.tokens.tags.len - 1), null)).?;
        try t.expectEqual(2, caps.depth(name).?);
        try t.expectEqual(2, caps.get(name, &.{}).?.count);
        try t.expectEqual(0, caps.get(name, &.{0}).?.count);
        try t.expectEqual(2, caps.get(name, &.{1}).?.count);
        const frag = caps.get(name, &.{ 1, 1 }).?.fragment;
        try t.expectEqual(3, frag.end - frag.start);
    }
    for ([_][]const u8{ "$($e:expr)* @", "$p:pat |", "$x:ty $(,)? @" }) |src| {
        const invalid = try tt.lex(a, symbols, src, .rust2021);
        try t.expectError(
            error.InvalidFragmentFollower,
            compile(a, a, invalid, 0, @intCast(invalid.tokens.tags.len - 1)),
        );
    }
    // `_` is a name like another: `$_:tt` takes the `$` that a macro in the body needs.
    const dollar = try tt.lex(a, symbols, "$_:tt", .rust2021);
    const taken = (try run(a, dollar, 0, 4, try tt.lex(a, symbols, "$", .rust2021), 0, 1, null)).?;
    try t.expectEqual(0, taken.depth(try symbols.intern("_")).?);
    const twice = try tt.lex(a, symbols, "$_:tt $_:tt", .rust2021);
    try t.expectError(error.DuplicateBinding, compile(a, a, twice, 0, 8));
    const noted = try tt.lex(a, symbols, "a /// said of b\n b", .rust2021);
    const plain = try tt.lex(a, symbols, "a b", .rust2021);
    try t.expect(try run(a, noted, 0, @intCast(noted.tokens.tags.len - 1), plain, 0, 2, null) != null);
    const single = try tt.lex(a, symbols, "x", .rust2021);
    const expr = try tt.lex(a, symbols, "$x:expr", .rust2021);
    const matcher = try compile(a, a, expr, 0, 4);
    try t.expectError(error.FragmentParserUnavailable, matcher.match(a, single, 0, 1, null));
    const fixture = struct {
        fn parse(_: A, _: *const tokens.Tokens, mode: entry.Entry, at: u32) A.Error!entry.Parsed {
            return .{ .node = .none, .tree = .{}, .end = if (mode == .expr_2021) at + 1 else at };
        }
    };
    const matched = (try matcher.match(a, single, 0, 1, fixture.parse)).?;
    try t.expectEqual(Fragment.expr, matched.get(name, &.{}).?.fragment.kind);
    for ([_][]const u8{ "$($i:ident)* $j:ident", "$(x)* $(x)*" }) |src| {
        const amb = try tt.lex(a, symbols, src, .rust2021);
        try t.expectError(error.Ambiguous, run(a, amb, 0, @intCast(amb.tokens.tags.len - 1), single, 0, 1, null));
    }
    try t.expect(try run(a, pattern, 0, end, single, 0, 1, null) == null);
    // A keyword that begins no type ends the arm, and a path or a pattern takes it as before.
    const parse = @import("../syntax/parse.zig").parse;
    for ([_]struct { []const u8, []const u8, error{InvalidFragment}!bool }{
        .{ "$ty:path { $($field:ident : $fty:ty),* $(,)? }", "Block(bytes: [u8; 16])", false },
        .{ "$ty:ident ( $($bind:ident : $fty:ty),* $(,)? )", "Block(bytes: [u8; 16])", true },
        .{ "$ty:path", "::m::Block(bytes: [u8; 16])", false },
        .{ "$ty:path", "Fn(m::T, [u8; 16]) -> u8", true },
        .{ "$x:ty : $y:ident", "const N: usize", false },
        .{ "$x:ty : $y:ident", "mut : usize", false },
        .{ "$x:ty : $y:ident", "Self: usize", true },
        .{ "$x:ty : $y:ident", "union: usize", true },
        .{ "$x:ty : $y:ident", "dyn A: usize", true },
        .{ "$t:ty = $e:expr", "dyn A += 1", true },
        .{ "$t:ty = $e:expr", "(A) += 1", true },
        .{ "$t:ty = $e:expr", "<u8 as A>::B=0", true },
        .{ "$t:ty = $e:expr", "<u8 as A>::B+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "(<T>::X)+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "(?<T>::X)+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "?<T>::X+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "A + <T>::X+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "dyn A + <T>::X+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "impl (<T>::X)+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "for<'a> <T>::X+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "dyn A<<T>::X>+=0", true },
        .{ "$t:ty = $e:expr", "Fn() -> dyn A+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "Fn() -> (dyn A)+=0", true },
        .{ "$t:ty = $e:expr", "Fn() -> <T>::X+=0", true },
        .{ "$t:ty = $e:expr", "(for<'a> Fn(&'a u8))+=0", true },
        .{ "$t:ty = $e:expr", "(?Sized) +=0", true },
        .{ "$t:ty = $e:expr", "(dyn A)+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "(A + B)+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "(A +)+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "('a)+=0", error.InvalidFragment },
        .{ "$t:ty = $e:expr", "u8 += 1", true },
        .{ "$t:ty : $e:expr", "dyn A + : 1", true },
        .{ "$t:ty [ $e:expr ]", "dyn A + [1]", true },
        .{ "$t:ty [ const $b:block ]", "dyn A + [const { 1 }]", true },
        .{ "$($n:tt : $t:ty)*", "x: u8 += : u8", true },
        .{ "$($n:tt : $t:ty)*", "x: u8 += 1", false },
        .{ "$($n:tt : $t:ty)*", "x: dyn A + yield : u8", true },
        .{ "$($n:tt : $t:ty)*", "x: dyn A + _ : u8", true },
        .{ "$($n:tt : $t:ty)*", "x: dyn A + <- : u8", true },
        .{ "$($n:tt : $t:ty)*", "x: dyn A + r#yield : u8", false },
        .{ "$($n:tt : $t:ty)*", "x: dyn A + + : u8", error.InvalidFragment },
        .{ "$($n:tt : $t:ty)*", "x: A + += : u8", error.InvalidFragment },
        .{ "$($n:tt : $t:ty)*", "x: &u8 + : u8", error.InvalidFragment },
        .{ "$x:expr", "const { 1 }", false },
        .{ "$x:expr", "if a {} else {}", true },
        .{ "$x:expr", "pub struct", false },
        .{ "$x:expr", "move || a", true },
        .{ "$x:pat", "ref a", true },
        .{ "$x:vis struct", "struct", true },
    }) |case| {
        errdefer std.debug.print("{s} on {s}\n", .{ case[0], case[1] });
        const rule = try tt.lex(a, symbols, case[0], .rust2021);
        const input = try tt.lex(a, symbols, case[1], .rust2021);
        const caps = run(
            a,
            rule,
            0,
            @intCast(rule.tokens.tags.len - 1),
            input,
            0,
            @intCast(input.tokens.tags.len - 1),
            parse,
        );
        if (case[2]) |expected| {
            try t.expectEqual(expected, (try caps) != null);
        } else |err| try t.expectError(err, caps);
    }
}
