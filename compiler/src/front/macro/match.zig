//! Macro matcher. Bindings borrow the invocation until transcription completes.
const std = @import("std");
const Allocator = std.mem.Allocator;
const token = @import("token.zig");
const MToken = token.MToken;
const Edition = @import("../edition.zig").Edition;
const isOpenDelim = token.isOpenDelim;
const isCloseDelim = token.isCloseDelim;
const findMatchingDelim = token.findMatchingDelim;
const skipFollowingItem = token.skipFollowingItem;
const tokEql = token.tokEql;

pub const BindingValue = union(enum) {
    raw_tt_slice: []const MToken,

    tokens: struct {
        slice: []const MToken,
        group_expr: bool = false,
    },
    list: std.ArrayListUnmanaged(BindingValue),

    pub fn materialize(self: *BindingValue, a: Allocator) Allocator.Error!void {
        if (self.* != .raw_tt_slice) return;
        const raw = self.raw_tt_slice;
        var list: std.ArrayListUnmanaged(BindingValue) = .empty;
        var pos: usize = 0;
        while (pos < raw.len) {
            const end = captureFragment(raw, pos, .tt, null).?;
            try list.append(a, .{ .tokens = .{ .slice = raw[pos..end] } });
            pos = end;
        }
        self.* = .{ .list = list };
    }
};

const Binding = struct {
    name: []const u8,
    val: BindingValue,
};

pub const Bindings = struct {
    inline_entries: [16]Binding = undefined,
    inline_len: u8 = 0,
    overflow: std.ArrayListUnmanaged(Binding) = .empty,

    fn entries(self: *const Bindings) [2][]const Binding {
        return .{ self.inline_entries[0..self.inline_len], self.overflow.items };
    }

    pub fn get(self: *Bindings, name: []const u8) ?*BindingValue {
        for (self.inline_entries[0..self.inline_len]) |*e| {
            if (std.mem.eql(u8, e.name, name)) return &e.val;
        }
        for (self.overflow.items) |*e| {
            if (std.mem.eql(u8, e.name, name)) return &e.val;
        }
        return null;
    }

    fn insert(self: *Bindings, a: Allocator, entry: Binding) Allocator.Error!void {
        if (self.inline_len == self.inline_entries.len) return self.overflow.append(a, entry);
        self.inline_entries[self.inline_len] = entry;
        self.inline_len += 1;
    }

    pub fn setSingle(self: *Bindings, a: Allocator, name: []const u8, val: []const MToken, group_expr: bool) Allocator.Error!void {
        const bv: BindingValue = .{ .tokens = .{ .slice = val, .group_expr = group_expr } };
        if (self.get(name)) |slot| {
            slot.* = bv;
            return;
        }
        try self.insert(a, .{ .name = name, .val = bv });
    }

    fn setRawTtSlice(self: *Bindings, a: Allocator, name: []const u8, raw: []const MToken) Allocator.Error!void {
        try self.insert(a, .{ .name = name, .val = .{ .raw_tt_slice = raw } });
    }

    fn appendRepeatedValue(self: *Bindings, a: Allocator, name: []const u8, val: BindingValue) Allocator.Error!void {
        if (self.get(name)) |slot| {
            try slot.materialize(a);
            if (slot.* == .tokens) slot.* = .{ .list = .empty };
            return slot.list.append(a, val);
        }
        var list: std.ArrayListUnmanaged(BindingValue) = .empty;
        try list.append(a, val);
        try self.insert(a, .{ .name = name, .val = .{ .list = list } });
    }

    fn ensureRepeatedExists(self: *Bindings, a: Allocator, name: []const u8) Allocator.Error!void {
        if (self.get(name) == null) try self.insert(a, .{ .name = name, .val = .{ .list = .empty } });
    }
};

pub fn matchPattern(a: Allocator, pat: []const MToken, input: []const MToken, bindings: *Bindings) Allocator.Error!bool {
    const end = try matchRange(a, pat, 0, input, 0, bindings);
    return end != null and end.? == input.len;
}

fn matchRange(
    a: Allocator,
    pat: []const MToken,
    p_start: usize,
    input: []const MToken,
    i_start: usize,
    bindings: *Bindings,
) Allocator.Error!?usize {
    var pi = p_start;
    var ii = i_start;

    while (pi < pat.len) {
        // Repetition `$( ... ) sep? (* | + | ?)`
        if (pat[pi].tag == .dollar and pi + 1 < pat.len and pat[pi + 1].tag == .l_paren) {
            const rep = Repetition.parse(pat, pi) orelse return null;
            const sub_pat = rep.body;
            const sep = rep.separator;
            const next_pi = rep.end;

            // Keep a fresh trailing tt repetition borrowed until indexed.
            if (sep == null and next_pi == pat.len and rep.kind != .optional and
                sub_pat.len == 4 and sub_pat[0].tag == .dollar and sub_pat[2].tag == .colon and
                std.mem.eql(u8, sub_pat[3].text, "tt") and bindings.get(sub_pat[1].text) == null)
            {
                if (rep.kind == .nonempty and ii >= input.len) return null;
                try bindings.setRawTtSlice(a, sub_pat[1].text, input[ii..]);
                ii = input.len;
                pi = next_pi;
                continue;
            }

            // Register empty repeated vars for zero-match `*` / `?`.
            try registerPatternVars(a, sub_pat, bindings);

            var count: usize = 0;
            const max_reps: usize = if (rep.kind == .optional) 1 else std.math.maxInt(usize);
            const rest_pat = pat[next_pi..];

            while (count < max_reps) {
                // If `*` or `?` or already >= 1 for `+`, check if remaining pattern matches right here
                // when next token clearly starts the rest_pat (non-greedy fallback for ambiguous tails like `$( $t:tt )* else { ... }`).
                if (rest_pat.len > 0 and (rep.kind != .nonempty or count >= 1)) {
                    if (isNextLiteralMatch(rest_pat, input, ii)) {
                        // A Rust matcher binds each name once. Probe only the suffix
                        // instead of cloning the entire growing prefix at each literal.
                        var probe_bindings = Bindings{};

                        if (try matchRange(a, rest_pat, 0, input, ii, &probe_bindings)) |final_end| {
                            if (final_end == input.len) {
                                for (probe_bindings.entries()) |entries| for (entries) |entry| {
                                    try bindings.insert(a, entry);
                                };

                                return final_end;
                            }
                        }
                    }
                }

                var iter_start = ii;
                if (count > 0) {
                    if (sep) |s| {
                        if (iter_start >= input.len or !tokEql(input[iter_start], s)) break;
                        iter_start += 1;
                    }
                }
                if (iter_start >= input.len) break;

                ii = try matchRepItem(a, sub_pat, input, iter_start, sep, rest_pat, bindings) orelse break;
                count += 1;
            }

            if (rep.kind == .nonempty and count == 0) return null;
            pi = next_pi;
            continue;
        }

        // Capture `$name:frag`
        if (pat[pi].tag == .dollar and pi + 3 < pat.len and pat[pi + 2].tag == .colon) {
            const var_name = pat[pi + 1].text;
            const frag = Fragment.fromDefinition(pat[pi + 3]);
            // A following metavariable or repetition has no literal dollar in
            // the input. Let fragment boundaries stop at either the optional
            // suffix or the enclosing separator, as in $($t:ty $(=> $u:ty)?),*.
            const follow: ?MToken = if (pi + 4 < pat.len and pat[pi + 4].tag != .dollar) pat[pi + 4] else null;
            const cap_end = frag.capture(input, ii, follow, false) orelse return null;
            try bindings.setSingle(a, var_name, input[ii..cap_end], frag.kind == .expr);
            ii = cap_end;
            pi += 4;
            continue;
        }

        // Nested delimiter group `( ... )`, `[ ... ]`, `{ ... }` in pattern: match matching delimited group in input!
        if (isOpenDelim(pat[pi].tag)) {
            if (ii >= input.len or input[ii].tag != pat[pi].tag) return null;
            const pat_close = findMatchingDelim(pat, pi) orelse return null;
            const inp_close = findMatchingDelim(input, ii) orelse return null;
            const sub_end = try matchRange(a, pat[pi + 1 .. pat_close], 0, input[ii + 1 .. inp_close], 0, bindings);
            if (sub_end == null or sub_end.? != (inp_close - (ii + 1))) return null;
            pi = pat_close + 1;
            ii = inp_close + 1;
            continue;
        }

        // Literal token match.
        if (ii >= input.len or !tokEql(pat[pi], input[ii])) return null;
        pi += 1;
        ii += 1;
    }

    return ii;
}

fn matchRepItem(
    a: Allocator,
    sub_pat: []const MToken,
    input: []const MToken,
    i_start: usize,
    sep: ?MToken,
    rest_pat: []const MToken,
    bindings: *Bindings,
) Allocator.Error!?usize {
    // If sub_pat is a single capture `$x:frag`, supply the repetition separator or rest_pat[0] as follow token!
    if (sub_pat.len == 4 and sub_pat[0].tag == .dollar and sub_pat[2].tag == .colon) {
        const follow: ?MToken = sep orelse (if (rest_pat.len > 0 and rest_pat[0].tag != .dollar) rest_pat[0] else null);
        const frag = Fragment.fromDefinition(sub_pat[3]);
        const repeated_type = sep == null and (frag.kind == .ty or frag.kind == .path);
        const cap_end = frag.capture(input, i_start, follow, repeated_type) orelse return null;
        if (cap_end == i_start) return null;
        try bindings.appendRepeatedValue(a, sub_pat[1].text, .{ .tokens = .{
            .slice = input[i_start..cap_end],
            .group_expr = frag.kind == .expr,
        } });
        return cap_end;
    }
    // Composite patterns must finish matching before committing nested captures.
    var iter_bindings = Bindings{};
    const end = try matchRange(a, sub_pat, 0, input, i_start, &iter_bindings) orelse return null;
    if (end == i_start) return null;
    for (iter_bindings.entries()) |entries| for (entries) |entry| {
        try bindings.appendRepeatedValue(a, entry.name, entry.val);
    };
    return end;
}

pub const Kind = enum { ident, lifetime, literal, block, tt, vis, item, meta, expr, ty, pat, path, stmt, unknown };
const fragments = std.StaticStringMap(Kind).initComptime(.{
    .{ "ident", .ident },
    .{ "lifetime", .lifetime },
    .{ "literal", .literal },
    .{ "block", .block },
    .{ "tt", .tt },
    .{ "vis", .vis },
    .{ "item", .item },
    .{ "meta", .meta },
    .{ "expr", .expr },
    .{ "ty", .ty },
    .{ "pat", .pat },
    .{ "path", .path },
    .{ "stmt", .stmt },
});

// The fragment specifier belongs to the definition. Captures may come from a
// different edition and must never change which arm wins.
const Fragment = struct {
    kind: Kind,
    edition: Edition,

    fn fromDefinition(spec: MToken) Fragment {
        if (std.mem.eql(u8, spec.text, "expr_2021")) return .{ .kind = .expr, .edition = .rust2021 };
        return .{ .kind = fragments.get(spec.text) orelse .unknown, .edition = spec.edition };
    }

    fn capture(self: Fragment, input: []const MToken, start: usize, follow: ?MToken, repeated_type: bool) ?usize {
        if (self.kind == .expr and start < input.len) {
            switch (self.edition) {
                .rust2015, .rust2018, .rust2021 => {
                    if (input[start].tag == .kw_const or std.mem.eql(u8, input[start].text, "_")) return null;
                },
                .rust2024, .blaze => {},
            }
        }
        const end = scanFragment(input, start, self.kind, follow, repeated_type) orelse return null;
        if (self.edition != .blaze) switch (self.kind) {
            .expr, .ty, .path, .block, .item, .stmt => if (usesExtension(input[start..end])) return null,
            .ident, .lifetime, .literal, .tt, .vis, .meta, .pat, .unknown => {},
        };
        return end;
    }
};

const context_words = std.StaticStringMap(enum { prefix, infix }).initComptime(.{
    .{ "with", .prefix },
    .{ "using", .prefix },
    .{ "linear", .prefix },
    .{ "via", .infix },
    .{ "is", .infix },
});

// Check syntax inside ordinary groups too. Macro arguments and attribute
// payloads are token trees: their contents belong to a different matcher.
fn usesExtension(tokens: []const MToken) bool {
    var i: usize = 0;
    var after_attribute: usize = 0;
    while (i + 1 < tokens.len) : (i += 1) {
        const t = tokens[i];
        if (isOpenDelim(t.tag) and i != 0) {
            const attr = tokens[i - 1].tag == .pound or
                (i >= 2 and tokens[i - 2].tag == .pound and tokens[i - 1].tag == .bang);
            const invocation = i >= 2 and tokens[i - 1].tag == .bang and tokens[i - 2].tag.isIdentLike();
            const rules = i >= 3 and tokens[i - 3].tag == .kw_macro_rules and tokens[i - 2].tag == .bang;
            if (attr or invocation or rules) {
                i = findMatchingDelim(tokens, i) orelse return false;
                if (attr) after_attribute = i + 1;
                continue;
            }
        }
        const next = tokens[i + 1].tag;
        if (t.tag == .kw_impl and next.isIdentLike() and i + 2 < tokens.len and tokens[i + 2].tag == .colon) return true;
        if (t.tag != .ident) continue;
        switch (context_words.get(t.text) orelse continue) {
            .prefix => if (next.isIdentLike() or next == .kw_Self or next == .kw_self or next == .kw_crate or next == .kw_super) return true,
            .infix => {
                if (i == after_attribute) continue;
                const prev = tokens[i - 1].tag;
                if (prev.isIdentLike() or prev == .kw_Self or prev == .kw_self or prev == .r_paren or prev == .r_bracket) return true;
                if ((prev == .gt or prev == .shr) and next.isIdentLike()) return true;
            },
        }
    }
    return false;
}

pub fn captureFragment(input: []const MToken, start: usize, frag: Kind, follow: ?MToken) ?usize {
    return scanFragment(input, start, frag, follow, false);
}

fn scanFragment(input: []const MToken, start: usize, kind: Kind, follow: ?MToken, repeated_type: bool) ?usize {
    if (start >= input.len) return null;
    // Internal dispatch arms often start with @. A broad expression
    // matcher must not take that marker away from the literal arm.
    if (kind == .expr and input[start].tag == .kw_mut) return null;
    if ((kind == .expr or kind == .ty or kind == .path) and input[start].tag == .at) return null;
    switch (kind) {
        .unknown => return start + 1,
        .ident => {
            if (input[start].tag.isAnyKeywordOrIdent()) return start + 1;
            return null;
        },
        .lifetime => {
            if (input[start].tag == .lifetime) return start + 1;
            return null;
        },
        .literal => {
            var i = start;
            if (input[i].tag == .minus and i + 1 < input.len) i += 1;
            return switch (input[i].tag) {
                .int_lit, .float_lit, .char_lit, .byte_lit, .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit, .c_str_lit, .raw_c_str_lit, .kw_true, .kw_false => i + 1,
                else => null,
            };
        },
        .block => {
            if (input[start].tag != .l_brace) return null;
            return (findMatchingDelim(input, start) orelse return null) + 1;
        },
        .tt => {
            if (isOpenDelim(input[start].tag)) {
                return (findMatchingDelim(input, start) orelse return null) + 1;
            }
            return start + 1;
        },
        .vis => {
            if (input[start].tag != .kw_pub) return start;
            var i = start + 1;
            if (i < input.len and input[i].tag == .l_paren) {
                i = (findMatchingDelim(input, i) orelse return null) + 1;
            }
            return i;
        },
        .item => {
            const end = skipFollowingItem(input, start);
            if (end == start) return null;
            return end;
        },
        .meta, .expr, .ty, .pat, .path, .stmt => {
            const is_ty_like = kind == .ty or kind == .path;
            var angle_depth: u32 = 0;
            var i = start;
            if (kind == .expr) {
                // Parameter commas belong to the closure. Only a leading
                // pipe opens parameters, so binary OR stays in the body.
                var head = start;
                if (input[head].tag == .kw_async) head += 1;
                if (head < input.len and input[head].tag == .kw_move) head += 1;
                if (head < input.len and input[head].tag == .pipe) {
                    i = head + 1;
                    while (i < input.len and input[i].tag != .pipe) : (i += 1) {
                        if (isOpenDelim(input[i].tag)) i = findMatchingDelim(input, i) orelse return null;
                    }
                    if (i + 1 >= input.len) return null;
                    i += 1;
                }
            }
            while (i < input.len) {
                if (angle_depth == 0) {
                    if (follow) |f| {
                        if (i > start and tokEql(input[i], f)) return i;
                    }
                    // In $ret:ty $body:block a brace starts the body.
                    if (is_ty_like and i > start and input[i].tag == .l_brace and input[i - 1].tag != .bang) return i;
                    // In `$($t:ty)*` there is no separator. A new type after a
                    // completed path or group starts the next capture. Keep path
                    // continuations, generic arguments and bounds together.
                    if (repeated_type and i > start) {
                        const prev = input[i - 1].tag;
                        const next = input[i].tag;
                        const complete = prev.isIdentLike() or prev == .kw_Self or prev == .gt or prev == .shr or isCloseDelim(prev);
                        if (complete and (next.isIdentLike() or next == .kw_Self or next == .amp or next == .star or next == .l_bracket or
                            (next == .l_paren and !prev.isIdentLike()))) return i;
                    }
                }
                if (isOpenDelim(input[i].tag)) {
                    i = (findMatchingDelim(input, i) orelse return null) + 1;
                    if (kind == .meta and follow == null) return i;
                    continue;
                }
                if (isCloseDelim(input[i].tag)) break;
                if (is_ty_like or (i > start and input[i - 1].tag == .colon_colon)) {
                    if (input[i].tag == .lt) {
                        angle_depth += 1;
                        i += 1;
                        continue;
                    }
                }
                if (angle_depth > 0) {
                    if (input[i].tag == .lt) {
                        angle_depth += 1;
                    } else if (input[i].tag == .gt) {
                        angle_depth -= 1;
                    } else if (input[i].tag == .shr) {
                        angle_depth = if (angle_depth >= 2) angle_depth - 2 else 0;
                    }
                    i += 1;
                    continue;
                }
                // A requested follow token cannot extend an expression past
                // another top-level boundary. Nested groups, generic arguments
                // and closure parameters have already been consumed above.
                const boundary = input[i].tag == .comma or input[i].tag == .semi or input[i].tag == .fat_arrow;
                if (boundary and (kind == .expr or is_ty_like)) return if (i == start) null else i;
                if (boundary and follow == null and i > start) return i;
                i += 1;
            }
            return if (i > start) i else null;
        },
    }
}

fn registerPatternVars(a: Allocator, pat: []const MToken, bindings: *Bindings) Allocator.Error!void {
    var i: usize = 0;
    while (i < pat.len) : (i += 1) {
        if (pat[i].tag == .dollar and i + 3 < pat.len and pat[i + 2].tag == .colon) {
            try bindings.ensureRepeatedExists(a, pat[i + 1].text);
            i += 3;
        }
    }
}

inline fn isNextLiteralMatch(rest: []const MToken, input: []const MToken, ii: usize) bool {
    if (rest[0].tag == .dollar or ii >= input.len or !tokEql(rest[0], input[ii])) return false;
    if (isOpenDelim(rest[0].tag)) return true;
    for (rest[1..], 1..) |tok, offset| {
        if (tok.tag == .dollar or isOpenDelim(tok.tag)) break;
        if (offset >= input.len - ii or !tokEql(tok, input[ii + offset])) return false;
    }
    return true;
}

/// Both sides of a rule use the same repetition syntax.
pub const Repetition = struct {
    body: []const MToken,
    separator: ?MToken,
    kind: enum { many, nonempty, optional },
    end: usize,

    pub fn parse(tokens: []const MToken, dollar: usize) ?Repetition {
        const close = findMatchingDelim(tokens, dollar + 1) orelse return null;
        var i = close + 1;
        var separator: ?MToken = null;
        while (i < tokens.len) : (i += 1) {
            const tag = tokens[i].tag;
            if (tag == .star or tag == .plus or tag == .question) {
                return .{
                    .body = tokens[dollar + 2 .. close],
                    .separator = separator,
                    .kind = if (tag == .star) .many else if (tag == .plus) .nonempty else .optional,
                    .end = i + 1,
                };
            }
            if (separator != null) return null;
            separator = tokens[i];
        }
        return null;
    }
};

test "expr cannot absorb an internal dispatch marker or skip a separator to reach its follow token" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const pat = try token.lexToMTokens(a, "$head:expr ; $tail:expr", .{});
    for ([_][]const u8{ "@step a ; b", "a,b ; c", "a => b ; c", ", ; b", "a ; =>" }) |src| {
        var bindings = Bindings{};
        try std.testing.expect(!try matchPattern(a, pat, try token.lexToMTokens(a, src, .{}), &bindings));
    }
    var bindings = Bindings{};
    const valid = try token.lexToMTokens(a, "|x, y| f(x, y) ; g::<A, B>()", .{});
    try std.testing.expect(try matchPattern(a, pat, valid, &bindings));
}

test "macro fragment grammar follows the definition even inside repetitions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = struct { pattern: []const u8, input: []const u8, grammar: enum { all, modern, blaze, never } };
    for ([_]Case{
        .{ .pattern = "$x:expr", .input = "_", .grammar = .modern },
        .{ .pattern = "$($x:expr),+", .input = "a, const { 1 }", .grammar = .modern },
        .{ .pattern = "$x:expr_2021", .input = "const { 1 }", .grammar = .never },
        .{ .pattern = "$x:expr_2021", .input = "(const { 1 })", .grammar = .all },
        .{ .pattern = "$x:expr", .input = "with log = f() { call() }", .grammar = .blaze },
        .{ .pattern = "$x:expr", .input = "f(with W { g() })", .grammar = .blaze },
        .{ .pattern = "$x:expr", .input = "f::<T via W>()", .grammar = .blaze },
        .{ .pattern = "$($x:ty),+", .input = "A, Set<T via W>", .grammar = .blaze },
        .{ .pattern = "$x:expr", .input = "with.via(using, is, linear)", .grammar = .all },
        .{ .pattern = "$x:expr", .input = "{ #[allow(unused)] via(); }", .grammar = .all },
        .{ .pattern = "$x:expr", .input = "other!(with W { T via W })", .grammar = .all },
        .{ .pattern = "$($x:tt)*", .input = "T via W", .grammar = .all },
    }) |case| {
        const input = try token.lexToMTokens(a, case.input, .{ .edition = .blaze });
        for ([_]Edition{ .rust2015, .rust2018, .rust2021, .rust2024, .blaze }) |edition| {
            const pat = try token.lexToMTokens(a, case.pattern, .{ .edition = edition });
            var bindings = Bindings{};
            const expected = switch (case.grammar) {
                .all => true,
                .modern => edition == .rust2024 or edition == .blaze,
                .blaze => edition == .blaze,
                .never => false,
            };
            try std.testing.expectEqual(expected, try matchPattern(a, pat, input, &bindings));
        }
    }
}
